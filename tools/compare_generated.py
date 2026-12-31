#!/usr/bin/env python3
"""Compare the types that two commits infer for generated programs.

    python3 -B tools/compare_generated.py BASE NEW DIR SEED/COUNT... [--generator FILE]
                                          [--jobs N] [--timeout S] [--reuse OLD]

BASE and NEW are commits of this repository. The tool builds each from `git
archive`, so no uncommitted change can enter, and gives both compilers the same
programs: COUNT different ones for every SEED. It prints each program that BASE
types and that NEW refuses (LOST) or gives another type (CHANGED). A type is
REORDERED instead when it differs only in the order of the atoms between a pair of
brackets, or in its line breaks: `∃n[1 ≤ n ∧ n ≤ 2]` and `∃n[n ≤ 2 ∧ 1 ≤ n]`. Such types
have a line of their own below the counts, and count as other types too. The tool
does not see an equation turned round, a renamed variable, or another order around
a nested pair of brackets, and calls those CHANGED.

The programs come from the function `program` of a Python file, by default
`tools/generators/packages.py`. The function takes a `random.Random` and returns
the source of one program. It must draw all its choices from that argument. This
is a whole generator:

    def program(rnd):
        return f"let f = fun x -> x + {rnd.randrange(9)}\\n"

A generator with fewer than COUNT programs gives those that a long search finds,
and the tool prints how many.

`tools/generators/` has these generators:

    packages.py        chains of packages, each returning what an earlier one returns
    lists.py           recursions over lists with `num` lengths
    recs.py            recursive local functions that return each other's packages
    hidden_indices.py  constructors with hidden indices, opened by a `let` pattern
    levels.py          local functions beside packages and match arms, over the order
                       and the lattice sort
    refined_parameters.py  match arms on a tag that fix the types of outer parameters
    bounds.py          integers left open between bounds with coefficients
    branch_functions.py  local functions bound inside and outside the branches that
                       call them, in pairs and under other `let` bindings
    self_calls.py      local functions that return their own package, or one whose
                       type a later use tells
    mixed_arms.py      recursive functions whose arms return values of different or
                       hidden types
    outer_bounds.py    bounds between the result of a local function and outer values
    local_bounds.py    bounds on what local functions return, when they return each
                       other's packages, so that the search often starts again
    constraints.py     constructors with written constraints, functions with guards
                       that are called or passed on, and arms that cannot match

Give a changed generator a new name, because pull requests cite programs by
generator and SEED/COUNT. `tools/test_compare_generated.py` pins what each one draws.

A compiler types a program when it exits with 0: inference and the checker accept
the program, and `ocamlc` compiles its export. The type is the text of the
`.gadti` file, so a renamed type variable is a change too. Any other exit status
is a refusal. The checker runs with `-check_timeout 0`. Only z3's resource limit
then stops a query, so a busy box does not change a verdict.

A run is undecided when it reaches the time limit, a signal kills it, or z3 stops
answering it. It shows neither agreement nor loss. The tool lists such a program unless BASE refuses it,
because then nothing can be lost. To decide it, repeat the command in a new DIR
with `--reuse` and a longer `--timeout`, and with `--jobs 1` if the box was busy.

`--reuse OLD` takes answers from OLD, the DIR of an earlier run. It takes one for
the same program when the executable, the options, z3, `ocamlc`, the box and the
tool's own files are unchanged. An undecided program always runs again, and so does one for which OLD
has two different results, as when one of two equal compilers reached the limit. SEED, COUNT and the generator
may differ, since they only choose the programs. OLD has a side's answers once
that side finished all its programs. The tool changes nothing in OLD.

What it writes: DIR, which must not exist. DIR keeps both source trees with their
builds, and the results of each side in a `.results.json`. Each program that ran
has a directory with its source, the compiler's output and the files that the
compiler wrote. Choose a DIR outside the checkout.

It needs `dune`, `ocamlc` and `ocaml` from one switch and `z3` on `PATH`.
Variables that start with `INVARGENT_`, `OUNIT_` or `DUNE_` do not reach the
builds and the compilers.

Exit codes:
  0  NEW gives every program that BASE types the same type
  1  a program is lost or has another type, if only in the order of the bounds
  2  usage error, a build that fails, or programs that show nothing because BASE
     refuses them all
  3  no program is lost or changed, but some are undecided
"""

import argparse
from collections import Counter
import concurrent.futures
import difflib
import json
import os
from pathlib import Path
import random
import re
import runpy
import signal
import subprocess
import sys
import traceback
from typing import NamedTuple, Optional

import compare_hole_sweeps as sweeps
import diff_hole_reports
from diff_hole_reports import RAW, ToolError, printable

GENERATOR = Path(__file__).resolve().parent / "generators" / "packages.py"
# The files that run a compiler and turn what it did into a result, as they are when
# the tool starts. An edit during a run must not put two versions under one key.
TOOL = [sweeps.digest(module) for module in
        (__file__, sweeps.__file__, diff_hole_reports.__file__)]
# Draws in a row that repeat earlier programs before a generator counts as exhausted.
REPEATS = 10000
# Lines of an answer or of a difference to print. DIR has the rest.
SHOWN = 20

# What the compiler prints before anything else when it rejects its command line.
OPTION_ERROR = re.compile(r".+\nInvarGenT version .*Usage: ")
# The compiler gave up on z3. Its verdicts say [refuted] or [undecided] instead.
SOLVER_FAILURE = re.compile(r"^Checker: z3 (?:has not answered for|stopped responding).*", re.M)
# One attempt of the compiler to compile its export. An excerpt of the export that
# `ocamlc` prints cannot start a line like this.
ATTEMPT = re.compile(r'^InvarGenT: Command "ocamlc .*" exited with code (\d+)$', re.M)
# Brackets without another pair inside, whose atoms can be split without parsing.
BOUNDS = re.compile(r"\[([^\[\]]*)\]")

ANSWER, REFUSED, UNDECIDED = "answer", "refused", "undecided"
REJECTED = "ocamlc rejects the export"


class Case(NamedTuple):
    name: str  # Also the path of its directory.
    source: str  # This and the results are bytes decoded with RAW, which loses none.
    options: tuple


class Result(NamedTuple):
    kind: str
    text: str  # The file that the compiler wrote, or why there is none.
    attempt: Optional[int] = None  # The `ocamlc` run that accepts the export, from 1.


# The compilers that run now. Each leads a process group with its z3 and `ocamlc`.
running = set()


def kill(process):
    try:
        os.killpg(process.pid, signal.SIGKILL)
    except (ProcessLookupError, PermissionError):
        pass  # It has ended. For a group of zombies, macOS gives the second error.


def run_compiler(command, log, directory, timeout):
    """The exit status of `command`, whose output goes to the new file `log`, or
    None at the time limit."""
    with open(log, "xb") as out:
        process = subprocess.Popen(command, cwd=directory, env=sweeps.environment(),
                                   stdin=subprocess.DEVNULL, stdout=out, stderr=subprocess.STDOUT,
                                   start_new_session=True)
    running.add(process)
    try:
        status = process.wait(timeout)
        if status < 0:
            kill(process)  # What it started can still run.
        return status
    except subprocess.TimeoutExpired:
        kill(process)
        process.wait()
        return None
    finally:
        running.discard(process)


def run_case(compiler, case, directory, written, timeout):
    """Run `compiler` in the new `directory`. Its answer is the file `written`."""
    directory.mkdir(parents=True)
    (directory / "p.gadt").write_bytes(case.source.encode(**RAW))
    log = directory / "log"
    status = run_compiler([compiler, *case.options, "p.gadt"], log, directory, timeout)
    if status is None:
        return Result(UNDECIDED, f"no answer in {timeout:g} s")
    if status < 0:
        return Result(UNDECIDED, f"killed by signal {-status}")
    output = log.read_text(encoding="utf-8", errors="replace")
    attempts = ATTEMPT.findall(output)
    if status == 0:
        return Result(ANSWER, (directory / written).read_bytes().decode(**RAW), len(attempts) or None)
    if OPTION_ERROR.match(output):
        raise ToolError(f"{compiler} rejects the options of {case.name}; see {log}")
    if attempts and attempts[-1] != "0":
        return Result(REFUSED, REJECTED)
    if failure := SOLVER_FAILURE.search(output):
        return Result(UNDECIDED, failure[0])
    lines = [line for line in output.splitlines()
             if line and not line.startswith(("File ", "{no loc}"))]
    return Result(REFUSED, lines[0] if lines else f"exit status {status}")


def earlier(old, wanted):
    """The results of the records in `old` that have the inputs `wanted`, by source
    and options, without the undecided ones. Both sides of `old` can have these
    inputs, and a program with two different results is left out."""
    results = {}
    for path in sorted(old.glob("*.results.json")):
        try:
            record = json.loads(path.read_text(encoding="utf-8"))
            if record["inputs"] == wanted:
                for source, options, kind, text, attempt in record["results"]:
                    results.setdefault((source, tuple(options)), set()).add(
                        Result(kind, text, attempt))
        except (OSError, ValueError, KeyError, TypeError):
            pass  # A damaged record is as good as none.
    return {key: next(iter(found)) for key, found in results.items()
            if len(found) == 1 and next(iter(found)).kind != UNDECIDED}


def run_side(name, tree, cases, written, args):
    """The results of one compiler on all `cases`, in their order."""
    compiler = sweeps.executable(tree, "Main")
    wanted = {"tool": TOOL, "executable": sweeps.digest(compiler), "written": written, **sweeps.machine(),
              "ocamlc": sweeps.program("ocamlc", "-version")}
    known = earlier(args.reuse, wanted) if args.reuse else {}
    directory = tree.with_name(tree.name + ".programs")

    def result(case):
        return (known.get((case.source, case.options))
                or run_case(compiler, case, directory / case.name, written, args.timeout))

    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        futures = [pool.submit(result, case) for case in cases]
        try:
            results = [future.result() for future in futures]
        except BaseException:
            pool.shutdown(wait=False, cancel_futures=True)
            for process in list(running):
                kill(process)
            raise
    if args.reuse:
        reused = sum((case.source, case.options) in known for case in cases)
        print(f"{name}: {reused} of {len(cases)} results are reused from {args.reuse}")
    # The renaming keeps a half-written record from ever having its final name.
    record = tree.with_name(tree.name + ".results.json")
    part = record.with_suffix(".part")
    part.write_text(json.dumps({"inputs": wanted, "results": [
        [case.source, case.options, *found] for case, found in zip(cases, results)]}, indent=1),
        encoding="utf-8")
    part.rename(record)
    return results


def in_order(text):
    """`text` with the atoms of each pair of brackets sorted, and without line breaks."""
    return BOUNDS.sub(lambda bounds: f"[{' ∧ '.join(sorted(bounds[1].split(' ∧ ')))}]",
                      " ".join(text.split()))


def verdict(before, after, noun):
    if before.kind == REFUSED:
        return "gained" if after.kind == ANSWER else "not in the base"
    if UNDECIDED in (before.kind, after.kind):
        return "UNDECIDED"
    if after.kind == REFUSED:
        return "LOST"
    if before.text == after.text:
        return "same"
    if noun == "type" and in_order(before.text) == in_order(after.text):
        return "REORDERED"
    return "CHANGED"


def print_lines(lines):
    for line in lines[:SHOWN]:
        print("   " + printable(line).replace("\r", "\\r"))
    if len(lines) > SHOWN:
        print(f"   ... and {len(lines) - SHOWN} more lines")


def print_difference(case, before, after, found, show_source):
    if show_source:
        print(f"-- {found} {case.name}\n{printable(case.source.rstrip())}")
    else:
        print(f"-- {found} {case.name}: {' '.join(case.options)}")
    if found in ("CHANGED", "REORDERED"):
        # `splitlines` would also split at a carriage return, and hide it.
        lines = difflib.unified_diff(before.text.split("\n"), after.text.split("\n"),
                                     "base", "new", lineterm="", n=0)
        print_lines([line for line in lines if not line.startswith("@@")])
        return
    for side, result in (("base", before), ("new", after)):
        if result.kind != ANSWER:
            print(f"   {side}: {result.kind}: {printable(result.text)}")
        elif show_source:
            print(f"   {side}:")
            # The program itself shows its external values.
            print_lines([line for line in result.text.splitlines()
                         if line and not line.startswith("external ")])


def shown(names):
    return ", ".join(names[:SHOWN]) + (f" and {len(names) - SHOWN} more" if len(names) > SHOWN else "")


def report_attempts(cases, base, new, path):
    """Write to the new file `path` which run of `ocamlc` accepts each export of each
    side, or why none does, and print a summary."""
    def outcome(result):
        if result.kind == ANSWER:
            return str(result.attempt or "not reported")
        return f"{result.kind}: {printable(result.text)}".replace("\t", " ")

    with open(path, "x", encoding="utf-8") as out:
        print("export", "base", "new", sep="\t", file=out)
        for case, before, after in zip(cases, base, new):
            print(case.name, outcome(before), outcome(after), sep="\t", file=out)
    for side, results in (("base", base), ("new", new)):
        for attempt in sorted({result.attempt for result in results if result.attempt}):
            names = [case.name for case, result in zip(cases, results) if result.attempt == attempt]
            print(f"{side}: attempt {attempt} of ocamlc accepts {len(names)} exports"
                  + (f": {shown(names)}" if attempt > 1 else ""))
        names = [case.name for case, result in zip(cases, results) if result.text == REJECTED]
        if names:
            print(f"{side}: no attempt of ocamlc accepts {len(names)} exports: {shown(names)}")
        names = [case.name for case, result in zip(cases, results)
                 if result.kind == ANSWER and result.attempt is None]
        if names:
            print(f"{side}: {len(names)} exports without a report of ocamlc: {shown(names)}")
    moved = [f"{case.name} ({before.attempt} to {after.attempt})"
             for case, before, after in zip(cases, base, new)
             if before.attempt and after.attempt and before.attempt != after.attempt]
    print(f"{len(moved)} exports are accepted at another attempt" + (f": {shown(moved)}" if moved else ""))
    print(f"{path} has the attempt of every export")


def compare(cases, base, new, noun, show_source):
    """Print the differences and the counts. Return the exit status."""
    if all(result.kind == REFUSED for result in base):
        raise ToolError(f"the base refuses all {len(cases)} programs, so they show nothing")
    verdicts = [verdict(before, after, noun) for before, after in zip(base, new)]
    for wanted in ("LOST", "CHANGED", "REORDERED", "UNDECIDED"):
        for case, before, after, found in zip(cases, base, new, verdicts):
            if found == wanted:
                print_difference(case, before, after, wanted, show_source)
    counts = Counter(verdicts)
    others = counts["CHANGED"] + counts["REORDERED"]
    print(f"{len(cases)} programs: {counts['same']} with the same {noun}, {counts['LOST']} lost, "
          f"{others} with another {noun}, {counts['UNDECIDED']} undecided, and "
          f"{counts['gained'] + counts['not in the base']} that the base refuses. "
          f"Of these, the new commit gives {counts['gained']} one.")
    if noun == "type" and others:
        print(f"Of the {others} with another type, {counts['REORDERED']} differ only in the order "
              "of the bounds.")
    if counts["LOST"] or others:
        return 1
    return 3 if counts["UNDECIDED"] else 0


def compare_sides(cases, trees, written, noun, args, show_source=False, attempts=False):
    """Run both compilers and print what differs. Return the exit status."""
    results = [run_side(name, tree, cases, written, args)
               for name, tree in zip(("base", "new"), trees)]
    try:
        status = compare(cases, *results, noun, show_source)
    finally:
        # A base that refuses everything is an error, and the attempts can say why.
        if attempts:
            report_attempts(cases, *results, args.dir / "attempts.tsv")
    print(f"The results are in {args.dir}/*.results.json, and the files of the programs that ran "
          "in *.programs/ there")
    return status


def draw(generator, seeds):
    """The cases of all seeds, without repeated programs."""
    try:
        program = runpy.run_path(str(generator))["program"]
        cases, seen = [], set()
        for number, count in dict.fromkeys(tuple(map(int, seed.split("/"))) for seed in seeds):
            rnd, found, repeats = random.Random(number), 0, 0
            while found < count and repeats < REPEATS:
                source = program(rnd)
                if not isinstance(source, str):
                    raise TypeError(f"a program is a string, not {source!r}")
                if source in seen:
                    repeats += 1
                    continue
                seen.add(source)
                found, repeats = found + 1, 0
                cases.append(Case(f"{number}-{count}/{found}", source, ("-check_timeout", "0")))
            print(f"seed {number}: {found} programs")
    except Exception as exc:
        raise ToolError(f"{generator} fails: {type(exc).__name__}: {exc}") from exc
    return cases


def run(args):
    cases = draw(args.generator, args.seeds)
    commits = sweeps.two_commits(args.base, args.new)
    sys.stdout.flush()
    sweeps.new_directory(args)
    trees = sweeps.tree_paths(args.dir, commits)
    for commit, tree in zip(commits, trees):
        sweeps.build(commit, tree, "Main")
    return compare_sides(cases, trees, "p.gadti", "type", args, show_source=True)


def arguments(doc):
    """The options that every comparison of two compilers has."""
    parser = argparse.ArgumentParser(description=doc.splitlines()[0])
    parser.add_argument("base")
    parser.add_argument("new")
    parser.add_argument("dir", type=lambda path: Path(os.path.abspath(path)))
    parser.add_argument("--jobs", type=int, default=2, help="programs to run at once")
    parser.add_argument("--timeout", type=float, default=60, help="seconds for each program")
    parser.add_argument("--reuse", type=lambda path: Path(os.path.abspath(path)), metavar="OLD",
                        help="the DIR of an earlier run, whose results are used where nothing changed")
    return parser


def finish(name, run, args):
    """The exit status of `run`. An error gives 2, since 1 says that something is
    lost or changed."""
    try:
        return run(args)
    except Exception as exc:
        if not isinstance(exc, (OSError, ValueError, subprocess.CalledProcessError, ToolError)):
            traceback.print_exc()
        print(f"{name}: {exc}", file=sys.stderr)
        return 2


def main(argv=None):
    parser = arguments(__doc__)
    parser.add_argument("seeds", nargs="+", type=sweeps.seed_and_count, metavar="SEED/COUNT")
    parser.add_argument("--generator", type=Path, default=GENERATOR, metavar="FILE",
                        help="a Python file whose `program(rnd)` returns a program")
    return finish("compare_generated", run, parser.parse_args(argv))


# A signal to the tool does not reach the compilers' process groups, so the tool
# has to unwind and kill them.
def unwind_on_sigterm():
    signal.signal(signal.SIGTERM, lambda number, _: sys.exit(128 + number))


if __name__ == "__main__":
    unwind_on_sigterm()
    sys.exit(main())

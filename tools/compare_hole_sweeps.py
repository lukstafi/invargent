#!/usr/bin/env python3
"""Compare the wide hole sweeps of two commits, program by program.

    python3 -B tools/compare_hole_sweeps.py BASE NEW DIR SEED/COUNT... [--jobs N]
                                            [--judge new|base|each] [--reuse OLD]
                                            [--again]

BASE and NEW are commits of this repository. The tool builds each from `git
archive`, so no uncommitted change can enter, and runs the wide sweeps of
`src/HoleFillTest.ml` on both for every SEED/COUNT. It prints both commits and
every program whose verdict differs. First come the disagreements that BASE
lacks, then the reports that were right in BASE and that NEW withholds. A
refused split that also calls a live arm dead is only among the former.

The test draws and judges the programs, so both builds get the one of NEW, or
of BASE with `--judge base`. A change to the judge then never looks like a
change to the reports. The test may not compile against the other commit's
compiler: a test of NEW that names a new error message by its constant does not
compile with BASE, which lacks the constant. `--judge base` then judges both,
but it exercises nothing that NEW changed in the test. If neither test compiles
with both, `--judge each` leaves each commit its own, and then a difference can
come from the judge.

A disagreement is one filling that a program's report wrongly admits or
excludes, a hole refused needlessly, or an exception that stopped the judge. The
rows are compared without the lists of known disagreements, so adding an entry
to a list hides nothing. When NEW draws a program that BASE does not, all its
disagreements are new.

With `--again`, a second pass tries more fillings on each report that the first
one does not contradict. A report that they contradict is then a disagreement,
and no longer counts as a right one that NEW withholds. The tool prints how many
reports the second pass judged on each side. It takes several times as long as
the first pass. The judge must know `INVARGENT_HOLE_SWEEP_AGAIN`.

The second pass has a time limit for each program and one for each family. A
program that reaches a limit is undecided on that side: more fillings could
contradict its report. The tool lists each such program with the sides, and
counts them in its last line. A filling of the second pass that contradicts only
the report of NEW is unconfirmed when BASE is undecided, since BASE may not have
tried it. It is printed, but it is no disagreement that BASE lacks.

A sweep counts only when every family finished, when it wrote one file of rows
for each, and when the two sides share a program. A file can be empty, because a
sweep may judge none of the programs that a family draws. The judge must know
`INVARGENT_HOLE_SWEEP_DIR` (#1283). The tool also stops when either compiler's
checker does not work, because the judge asks it before it blames a report. When
BASE or NEW is the commit checked out here, uncommitted changes stop the tool
too: the sweep would silently leave them out.

`--reuse OLD` takes a sweep from OLD, the DIR of an earlier run, when nothing
that decides its verdicts has changed. The tool builds both commits all the
same, then compares what `inputs` lists: the commit, the files of its judge, both
executables, SEED/COUNT with the other settings, z3, and the box. If anything
differs, it sweeps again. So it does when OLD's rows are not the ones that the
sweep wrote. For each sweep, the tool prints whether it was reused.

A sweep can be reused only when it has a record, which the tool writes last, once
the sweep finished and its rows were read. An interrupted run leaves its finished
sweeps to reuse and nothing of the others, and so does a run that is still going.
Two runs never write to one DIR, since each has to create its own. Two that start
together both sweep. A reused sweep is copied into DIR with its record, so OLD can
be deleted and DIR can be the next OLD. A DIR from before `--reuse` has no
records.

What it reads: the rows that `sweep_row` in `src/HoleFillTest.ml` writes. Each
line is a JSON object with exactly the fields `program`, `mark`, `verdict`,
`again`, `undecided` and `wrong`. Any other field, type or mark is an error, and so is a
program that occurs twice in a file. `again` says whether the second pass tried
every filling on the report, and `undecided` whether it reached a limit. A judge
from before that pass writes no `again`, so its rows count as not judged again,
and `--again` refuses them. A judge from before the limits writes no `undecided`,
and none of its rows are.

What it writes: DIR, which must not exist. Anything already at that path, a link
included, is an error. DIR keeps both source trees with their builds, the logs,
the records, and the rows, which have the verdict of every program. Choose a DIR
outside the checkout. The tool changes nothing in OLD.

It needs `dune` and `ocaml` from one switch and `z3` on `PATH`. Variables that
start with `INVARGENT_`, `OUNIT_` or `DUNE_` do not reach the builds and sweeps.
OUnit runs N workers, 2 by default, and stops a family after ten minutes, so
choose COUNT to fit.

Exit codes:
  0  NEW has no disagreement that BASE lacks
  1  NEW has one
  2  usage error, or a build or sweep that shows nothing
  3  NEW has none, but some programs are undecided
"""

import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shlex
import shutil
import subprocess
import sys

import diff_hole_reports
from diff_hole_reports import ToolError, printable

ROOT = Path(__file__).resolve().parent.parent
# The guard sweep is built on the hole sweep, so the two files go together.
JUDGE = ("src/HoleFillTest.ml", "src/GuardFillTest.ml")
# The tests that `sweep` runs.
SWEEPS = ("-only-name", "wide sweep")
# Variables that change how an OCaml program, `ocamlc` or z3 runs.
RUNTIME = ("OCAML", "CAML", "LD_", "DYLD_")
MARKS = {"-": "no verdict", "=": "agree", "i": "incomplete", "?": "unsettled",
         "u": "undecided", "r": "refused", "!": "disagree"}


def git(*args):
    proc = subprocess.run(["git", "-C", str(ROOT), *args], capture_output=True, text=True)
    if proc.returncode != 0:
        raise ToolError(f"git {args[0]}: {proc.stderr.strip() or proc.returncode}")
    return proc.stdout.strip()


def resolve(commit):
    return git("rev-parse", "--verify", "--quiet", "--end-of-options", commit + "^{commit}")


def environment(**more):
    kept = {name: value for name, value in os.environ.items()
            if not name.startswith(("INVARGENT_", "OUNIT_", "DUNE_"))}
    # The probe and the sweep run in other directories, and have to find the z3
    # that `machine` finds.
    path = os.pathsep.join(map(os.path.abspath, os.get_exec_path()))
    return {**kept, "PATH": path, **more}


def logged(command, log, **options):
    """The exit status of `command`, whose output goes to the new file `log`."""
    with open(log, "xb") as out:
        return subprocess.run(command, stdin=subprocess.DEVNULL, stdout=out,
                              stderr=subprocess.STDOUT, **options).returncode


def extract(commit, tree, *paths):
    archive = tree.with_suffix(".tar")
    git("archive", "--format=tar", f"--output={archive}", commit, *paths)
    subprocess.run(["tar", "-xf", str(archive), "-C", str(tree)], check=True)
    archive.unlink()


def build(commit, tree, *names, judge=None, checker=True):
    """Build the executables `names` of `commit` in the new directory `tree`,
    with the test of `judge` if that is given. With `checker`, the compiler's
    checker has to work."""
    tree.mkdir()
    extract(commit, tree)
    if judge not in (None, commit):
        extract(judge, tree, *JUDGE)
    log = tree.with_suffix(".build.log")
    if logged(["dune", "build", "--root", ".", *(f"./src/{name}.exe" for name in names)],
              log, cwd=tree, env=environment()) != 0:
        hint = "" if judge in (None, commit) else (
            f" with the judge of {judge}. If the judge names something that this commit lacks, "
            "try another --judge")
        raise ToolError(f"{commit} does not build{hint}; see {log}")
    if checker:
        diff_hole_reports.require_checker(commit, executable(tree, "Main"), 60, environment())


def executable(tree, name):
    return str(tree / "_build" / "default" / "src" / f"{name}.exe")


def read_rows(path, again=False):
    """The rows of one family, by program. With `again`, each must say whether
    the second pass judged it."""
    text = path.read_text(encoding="utf-8")
    if text and not text.endswith("\n"):
        raise ToolError(f"{path}: the last line is cut short")
    rows = {}
    for number, line in enumerate(text.split("\n")[:-1], 1):
        row = json.loads(line)
        if isinstance(row, dict) and not again:
            row.setdefault("again", False)
        if isinstance(row, dict):
            row.setdefault("undecided", False)
        if not (isinstance(row, dict)
                and row.keys() == {"program", "mark", "verdict", "again", "undecided", "wrong"}
                and isinstance(row["program"], str) and row["mark"] in list(MARKS)
                and isinstance(row["verdict"], str if row["mark"] != "-" else type(None))
                and isinstance(row["again"], bool) and isinstance(row["undecided"], bool)
                and (row["undecided"] or row["mark"] != "u")
                and isinstance(row["wrong"], list)
                and all(isinstance(item, str) for item in row["wrong"])
                and bool(row["wrong"]) == (row["mark"] == "!")):
            raise ToolError(f"{path}:{number}: not a row of a hole sweep, "
                            "or one of a judge without the second pass")
        if row["program"] in rows:
            raise ToolError(f"{path}:{number}: a second row for one program")
        rows[row["program"]] = row
    return rows


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def program(name, version_option):
    path = shutil.which(name, path=environment()["PATH"])
    if path is None:
        raise ToolError(f"{name} is not on PATH")
    version = subprocess.run([path, version_option], env=environment(), capture_output=True, text=True,
                             check=True).stdout
    return [os.path.realpath(path), digest(path), version]


def machine():
    """What decides a compiler's verdicts beside its executable and its input."""
    return {
        "runtime": {name: value for name, value in sorted(os.environ.items())
                    if name.startswith(RUNTIME)},
        "solver": program("z3", "--version"),
        "box": [platform.node(), platform.platform()],
    }


def inputs(commit, judge, tree, seed, jobs, again):
    """Everything that decides the verdicts of a sweep, as JSON holds it."""
    return {
        "commit": commit,
        "judge": [git("rev-parse", f"{judge}:{path}") for path in JUDGE],
        # These also depend on the compiler and the libraries of the switch.
        "executables": [digest(executable(tree, name)) for name in ("Main", "Tests")],
        "sweeps": list(SWEEPS),
        "settings": {"INVARGENT_HOLE_SWEEP": seed, "INVARGENT_CHECK_TIMEOUT_MS": "60000",
                     "INVARGENT_HOLE_SWEEP_AGAIN": "1" if again else "",
                     "OUNIT_SHARDS": str(jobs)},
        **machine(),
    }


def contents(directory):
    return {path.name: path.read_bytes() for path in sorted(directory.iterdir())}


def digests(files):
    return {name: hashlib.sha256(data).hexdigest() for name, data in files.items()}


def finished_sweep(old, wanted):
    """The rows' directory and files of a sweep in `old` with the inputs
    `wanted`, or None."""
    for path in sorted(old.glob("*.sweep-*.json")):
        try:
            record = json.loads(path.read_text(encoding="utf-8"))
            if record["inputs"] == wanted:
                files = contents(path.with_suffix(""))
                if record["rows"] == digests(files):
                    return path.with_suffix(""), files
        except (OSError, ValueError, KeyError, TypeError):
            pass  # A damaged sweep is as good as none.
    return None


def run_sweep(commit, tree, directory, settings):
    """Sweep into the empty `directory`. Return the number of families."""
    log = directory.with_name(directory.name + ".log")
    # OUnit leaves its own logs in the current directory.
    status = logged([executable(tree, "Tests"), *SWEEPS], log, cwd=tree,
                    env=environment(INVARGENT_HOLE_SWEEP_DIR=str(directory), **settings))
    lines = log.read_text(encoding="utf-8", errors="replace").splitlines()
    seed = settings["INVARGENT_HOLE_SWEEP"]
    done = re.match(rf"Hole sweep {seed} is complete: all (\d+) families finished",
                    lines[-1] if lines else "")
    # 3 says that the only failures are disagreements.
    if status not in (0, 3) or not done:
        raise ToolError(f"the sweep {seed} of {commit} did not finish; see {log}")
    return int(done[1])


def sweep(commit, judge, tree, seed, jobs, again, old):
    """The rows of all families, by family and program."""
    directory = tree.with_name(f"{tree.name}.sweep-{seed.replace('/', '-')}")
    directory.mkdir()
    wanted = inputs(commit, judge, tree, seed, jobs, again)
    found = finished_sweep(old, wanted) if old else None
    if found:
        print(f"The sweep {seed} of {commit} is reused from {found[0]}")
        for name, data in found[1].items():
            (directory / name).write_bytes(data)
    else:
        if old:
            print(f"The sweep {seed} of {commit} is new: {old} has no finished one "
                  "with the same inputs")
        sys.stdout.flush()
        families = run_sweep(commit, tree, directory, wanted["settings"])
    files = sorted(directory.iterdir())
    if not files:
        raise ToolError(f"the sweep of {commit} writes no rows; "
                        "its judge may lack INVARGENT_HOLE_SWEEP_DIR (#1283)")
    if not found and len(files) != families:
        raise ToolError(f"{len(files)} files of rows for {families} families in {directory}")
    rows = {(path.stem, program): row
            for path in files for program, row in read_rows(path, again).items()}
    # The renaming keeps a half-written record from ever having its final name.
    record = directory.with_name(directory.name + ".json")
    part = record.with_suffix(".part")
    part.write_text(json.dumps({"inputs": wanted, "rows": digests(contents(directory))}, indent=1),
                    encoding="utf-8")
    part.rename(record)
    return rows


def show(row):
    return "not drawn" if row is None else printable(row["verdict"] or MARKS["-"])


def withheld(before, after):
    """Whether a right report of `before` is missing from `after`."""
    return bool(before and after and before["mark"] in "=i"
                and (after["mark"] in "r-" or "refuses needlessly" in after["wrong"]))


def compare(base, new):
    """Print the differences. Return the number of disagreements that `base`
    lacks, the number of its right reports that `new` withholds, and the number
    of programs that are undecided on either side."""
    both = base.keys() & new.keys()
    if not both:
        raise ToolError("the two sweeps share no program")
    print(f"{len(both)} programs on both sides, {len(base) - len(both)} only in the base, "
          f"{len(new) - len(both)} only in the new commit")
    for name, rows in (("base", base), ("new", new)):
        counts = Counter(row["mark"] for row in rows.values())
        print(f"  {name}: " + ", ".join(f"{counts[mark]} {MARKS[mark]}" for mark in MARKS)
              + f"; {sum(row['again'] for row in rows.values())} judged again")
    changed = []
    for key in sorted(base.keys() | new.keys()):
        before, after = base.get(key), new.get(key)
        known = before["wrong"] if before else []
        added = [item for item in (after["wrong"] if after else []) if item not in known]
        # The first pass has no limit, so BASE tried everything that it finds.
        unconfirmed = bool(before and after and before["undecided"]
                           and (after["again"] or after["undecided"]))
        # A changed generator can replace every program of a family, so one that
        # a side did not draw is shown only when it adds a disagreement.
        if added or (before and after and before["verdict"] != after["verdict"]):
            changed.append((key, before, after, [] if unconfirmed else added,
                            withheld(before, after), added if unconfirmed else []))
    changed.sort(key=lambda change: (not change[3], not change[4]))
    for key, before, after, added, lost, unconfirmed in changed:
        print(f"-- {key[0]}\n{printable(key[1])}")
        print(f"   base: {show(before)}\n   new:  {show(after)}")
        for item in added:
            print(f"   NEW DISAGREEMENT: {printable(item)}")
        for item in unconfirmed:
            print(f"   UNCONFIRMED, since the base is undecided: {printable(item)}")
        if lost:
            print("   WITHHELD: the base has a right report")
    undecided = 0
    for key in sorted(base.keys() | new.keys()):
        sides = [name for name, rows in (("base", base), ("new", new))
                 if key in rows and rows[key]["undecided"]]
        if sides:
            undecided += 1
            print(f"UNDECIDED in {' and '.join(sides)}: {key[0]}\n{printable(key[1])}")
    return (sum(len(change[3]) for change in changed), sum(change[4] for change in changed),
            undecided)


def two_commits(base, new):
    """The hashes of both commits, which it also prints."""
    commits = [resolve(base), resolve(new)]
    if resolve("HEAD") in commits and git("status", "--porcelain", "--untracked-files=normal"):
        raise ToolError("the checkout has uncommitted changes, which the comparison would leave out")
    for name, commit in zip(("base", "new"), commits):
        print(f"{name}: {git('log', '-1', '--no-show-signature', '--format=%H %s', commit)}")
    print("Each side is built from an archive of its commit, without uncommitted changes.")
    if git("merge-base", *commits) != commits[0]:
        print("Note: the new commit does not contain the base.")
    return commits


def new_directory(args):
    """Create the directory of this run. Refuse a missing one to reuse."""
    if args.reuse and not args.reuse.is_dir():
        raise ToolError(f"no directory {args.reuse} to reuse")
    args.dir.mkdir()


def tree_paths(directory, commits):
    return [directory / f"{name}-{commit[:12]}" for name, commit in zip(("base", "new"), commits)]


def run(args):
    commits = two_commits(args.base, args.new)
    judges = {"new": commits[1:] * 2, "base": commits[:1] * 2, "each": commits}[args.judge]
    if judges[0] == judges[1]:
        print(f"Both are judged by {JUDGE[0]} of {judges[0]}.")
    else:
        print(f"Each is judged by its own {JUDGE[0]}, so a difference can come from the judge.")
    sys.stdout.flush()
    new_directory(args)
    trees = tree_paths(args.dir, commits)
    for commit, judge, tree in zip(commits, judges, trees):
        build(commit, tree, "Main", "Tests", judge=judge)
    totals = [0, 0, 0]
    for seed in dict.fromkeys(args.seeds):
        print(f"== sweep {seed}")
        rows = [sweep(commit, judge, tree, seed, args.jobs, args.again, args.reuse)
                for commit, judge, tree in zip(commits, judges, trees)]
        totals = [total + count for total, count in zip(totals, compare(*rows))]
        sys.stdout.flush()
    print(f"The verdict of every program is in {args.dir}/*.sweep-*/*.jsonl")
    print("To compare the reports of these builds on the suite's programs:\n  " + shlex.join(
        ["python3", "-B", "tools/diff_hole_reports.py",
         *(executable(tree, "Main") for tree in trees), "--check"]))
    new_wrong, new_withheld, undecided = totals
    print(f"{new_wrong} disagreements that the base lacks; "
          f"{new_withheld} right reports of the base withheld; "
          f"{undecided} programs undecided at the time limit")
    return 1 if new_wrong else 3 if undecided else 0


def seed_and_count(text):
    if not re.fullmatch(r"[0-9]+/[1-9][0-9]*", text):
        raise argparse.ArgumentTypeError(f"not SEED/COUNT with a positive COUNT: {text}")
    return text


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("base")
    parser.add_argument("new")
    parser.add_argument("dir", type=lambda path: Path(os.path.abspath(path)))
    parser.add_argument("seeds", nargs="+", type=seed_and_count, metavar="SEED/COUNT")
    parser.add_argument("--jobs", type=int, default=2, help="workers of each sweep")
    parser.add_argument("--again", action="store_true",
                        help="add the second pass, with more fillings")
    parser.add_argument("--reuse", type=lambda path: Path(os.path.abspath(path)), metavar="OLD",
                        help="the DIR of an earlier run, whose sweeps are used where nothing changed")
    parser.add_argument("--judge", choices=("new", "base", "each"), default="new",
                        help="the commit whose test judges both (each: its own)")
    args = parser.parse_args(argv)
    try:
        return run(args)
    except (OSError, ValueError, subprocess.CalledProcessError, ToolError) as exc:
        print(f"compare_hole_sweeps: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())

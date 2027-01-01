#!/usr/bin/env python3
"""Compare the hole reports that two InvarGenT compilers give for the test suite's programs.

    python3 tools/diff_hole_reports.py BASE NEW [--check] [--source FILE] [--jobs N]

BASE and NEW are compiler executables. The programs are the strings of FILE that
hold a `?`. Without `--source`, they are those of `src/InvarGenTTest.ml` and
`src/HoleFillTest.ml`. The option can be repeated. For each hole whose report
changed, the tool prints the fields that differ, puts each of `FILLINGS` in the
hole and prints which of them NEW type-checks. For a guard hole, it applies the
edit that each report suggests instead, BASE's as well as NEW's.

The field `incomplete` of a report can say that a filling can meet its
requirements and still make an arm unreachable. When NEW gives such a report, the
tool tries a refused filling again with `-allow_dead_code`, and says so when it
then type-checks. Any other refusal has to show in the report's goal or
requirements.

A line `refused` gives NEW's type error. A line `no verdict` says that NEW
stopped for another reason: the time limit, a search that found no answer, a
crash, or a message that `ERRORS` lacks. A filling or an edit that gets no
verdict may be right.

Each program that differs has a number. Before the last line, a tally counts what
NEW type-checks, refuses or gives no verdict, and names by number the programs
behind the last two groups and those with a hole that was not filled. It counts
the fillings, the guard edits that NEW suggests and those that only BASE suggests
apart. Under each group it says how many of its fillings type-check when they are
tried again with `-allow_dead_code`. After no verdict, such a success does not show
why the first try stopped. A refused filling can agree with the report, which may exclude it: compare
the two. A refused edit speaks against the report that suggests it.

The compilers run with `-no_check`. With `--check`, they make the hole reports
with the checker on, which needs `z3` on `PATH`. Only then can a report say that
`let f x y = if ? then x else y` needs no guard.
The fillings and edits are type-checked with the checker off in both cases.

A compiler whose checker does not work cannot make that claim. Its report gives
the checker's error instead, or, before #1257, reads as with `-no_check`.
`--check` therefore stops unless each compiler first accepts one small
program, `PROBE`. That promises nothing about a checker that fails later.

What it reads:
- Strings, as `tools/hole_programs.ml` finds them with OCaml's own lexer. It
  needs `ocaml` on `PATH`, or in `INVARGENT_OCAML`.
- The report is the hole's object in the `-holes_json` output, and the error
  that ends the program when there is one.

A test can build its program out of a fragment and definitions that the tool
does not see. The tool tries the string as a program, then after a prelude, then
there as the definition or the body of a function `f`. The prelude is the first
string that `src/HoleFillTest.ml` of this checkout binds with `let prelude =`,
and then `MORE_PRELUDE`. The tool compares every one of
these programs for which either compiler reports a hole. When several differ, it
prints the one with the most changed holes.

Two kinds of string show nothing, and the last line counts each of them, so that
a string the tool could not use never passes for an unchanged report. For the
first, neither compiler reports a hole. For the second, every program that has a
report uses a name that nothing defines, and both compilers leave all its holes
`unsolved`. `--verbose` lists both kinds.

What it does not do: apply the replacement of a case split, fill two holes at
once, or judge which report is right. It fills a hole only if one of the reports
has a goal and neither has a guard or a split. A report without a goal does not
say what kind of hole it is about. The tool says `not filled` when it tried
nothing in a hole. A program that exceeds the time limit counts as one with no
report.

Exit codes:
  0  no report differs
  1  some report differs
  2  usage or I/O error, or no program found
"""

import argparse
from collections import Counter
import concurrent.futures
import functools
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from typing import NamedTuple, Optional

ROOT = Path(__file__).resolve().parent.parent
SOURCES = [ROOT / "src" / "InvarGenTTest.ml", ROOT / "src" / "HoleFillTest.ml"]
EXTRACT = ROOT / "tools" / "hole_programs.ml"
FILLINGS = ("True", "0", "4", "(-1)", "(1, True)", "(fun z -> z)", "()")
# Names that the suite's fragments use and bind elsewhere.
PARAMETERS = "u v x y b g k"
PRELUDE_SOURCE = ROOT / "src" / "HoleFillTest.ml"
MORE_PRELUDE = """\
external let need_pos : ∀n[1 ≤ n]. Integer n → () = "fun _ -> ()"
external let invoke : ∀a, b. (a → b) → a → b = "fun f x -> f x"
external let app : ∀n. Integer n → (Integer n → Bool) → Bool = "fun x f -> f x"
"""


# The checker accepts this program when it works.
PROBE = "let f x = x + 1"

# The line that ends the hole reports, before any error.
NOTE = re.compile(r"^InvarGenT: \d+ typed holes?;.*\n?", re.MULTILINE)
UNDEFINED = re.compile(r"^Undefined (?:variable|constructor) .*", re.MULTILINE)
# The compiler's messages that show an error of the program, by how they start.
# Only these refuse an edit or a filling, so a new message gets no verdict until
# it is added here. `Contradiction` and `No answer` do not tell them apart:
# `Terms.convert` exchanges the two, and after either one the compiler can say
# that it could not decide, as `term abduction failed` does.
ERRORS = (
    "Type mismatch", "Type sort mismatch", "Type arity mismatch", "Sort mismatch", "sort mismatch",
    "Should not be existential", "Occurs check fail", "Unreachable match arm",
    "assert false is reachable", "The numeric constraints that hold in an arm contradict each other",
    "The written precondition is false", "Unsatisfiable integer precondition",
    "Unsatisfiable residual numeric constraint", "Lattice contradiction")
MESSAGE = re.compile(r"(?:Contradiction|No answer) in \w+: (.*)")
CONTRACT = re.compile(r"The written type of .* is a contract, and the inferred type needs more:")
# This one shows an error unless the compiler also names a limit to increase.
ABDUCTION = "numerical abduction failed"
INCREASE = "Perhaps increase the -"

# What can be tried in a hole, as the tally names it.
FILLED, NEW_EDIT, BASE_EDIT = (
    "Fillings", "Guard edits that NEW suggests", "Guard edits that only BASE suggests")

# Some programs of the suite are not valid UTF-8 on purpose, so their bytes pass
# through unchanged.
RAW = {"encoding": "utf-8", "errors": "surrogateescape"}


class ToolError(Exception):
    pass


class Try(NamedTuple):
    kind: str
    text: str
    accepted: Optional[bool]  # None without a verdict.
    error: str
    allowed: bool = False  # It type-checks with dead code allowed.


def printable(text):
    return text.encode(**RAW).decode("utf-8", errors="backslashreplace")


def extracted(*args):
    """The strings that `tools/hole_programs.ml` prints, without repetitions."""
    ocaml = os.environ.get("INVARGENT_OCAML", "ocaml")
    try:
        proc = subprocess.run([ocaml, str(EXTRACT), *map(str, args)], capture_output=True)
    except OSError as exc:
        raise ToolError(f"cannot run {ocaml}: {exc}") from exc
    if proc.returncode != 0:
        raise ToolError(proc.stderr.decode(errors="replace").strip())
    texts, rest = {}, proc.stdout
    while rest:
        length, _, rest = rest.partition(b"\n")
        texts[rest[:int(length)].decode(**RAW)] = None
        rest = rest[int(length):]
    return list(texts)


def hole_strings(*sources):
    return extracted(*sources)


@functools.cache
def read_prelude(source=PRELUDE_SOURCE):
    [text] = extracted("-first", "prelude", source)
    return text + MORE_PRELUDE


def candidates(text, prelude):
    yield text
    yield prelude + text
    if text.lstrip().startswith(("=", ":")):
        yield f"{prelude}let f {text}"
    else:
        yield f"{prelude}let f = {text}"
        yield f"{prelude}let f = fun {PARAMETERS} -> {text}"


def launch(compiler, program, timeout, *options, env=None):
    """The compiler's process on `program`, or None at the time limit."""
    with tempfile.TemporaryDirectory(prefix="invargent-holes-") as scratch:
        Path(scratch, "p.gadt").write_bytes((program + "\n").encode(**RAW))
        try:
            return subprocess.run([compiler, *options, "-no_sig", "-no_ml", "p.gadt"],
                                  cwd=scratch, env=env, capture_output=True, timeout=timeout,
                                  **RAW)
        except subprocess.TimeoutExpired:
            return None


def run(compiler, program, timeout, check=False, env=None):
    """The program's hole reports, and the errors beside them. The reports are
    None when the compiler gives none, and the errors are empty when all but
    the holes type-checks."""
    proc = launch(compiler, program, timeout, *([] if check else ["-no_check"]), "-holes_json",
                  env=env)
    if proc is None:
        return None, f"no answer in {timeout} s"
    holes = json.loads(proc.stdout)["holes"] if proc.stdout.startswith("{") else None
    # Without reports, the compiler prints most errors to standard output.
    messages = proc.stderr if holes is not None else proc.stdout + proc.stderr
    errors = NOTE.sub("", messages).rstrip("\n")
    # Exit status 1 with reports says that only the holes are missing.
    if proc.returncode == 0 or (proc.returncode == 1 and holes is not None):
        return holes, ""
    return holes, errors or f"exit status {proc.returncode}"


def verdict(compiler, program, timeout, *options):
    """Whether the compiler type-checks all but the holes of `program`, or None
    when it stopped without an answer; and the first line of its error."""
    # Beside `-holes_json`, it would not name the limit that it reached.
    proc = launch(compiler, program, timeout, "-no_check", *options)
    if proc is None:
        return None, f"no answer in {timeout} s"
    *reports, message = NOTE.split(proc.stdout + proc.stderr)
    if proc.returncode == 0 or (proc.returncode == 1 and reports):
        return True, ""
    # The message follows its location.
    lines = [line for line in message.splitlines() if line and not line.startswith("File ")]
    line = lines[0] if lines else f"exit status {proc.returncode}"
    reason = MESSAGE.match(line)
    refused = proc.returncode == 2 and (
        CONTRACT.match(line)
        or reason and (reason[1].startswith(ERRORS)
                       or reason[1] == ABDUCTION and INCREASE not in message))
    return (False if refused else None), line


def require_checker(name, compiler, timeout, env=None):
    """Refuse a compiler whose checker does not work. Two such compilers would
    seem to agree."""
    _, error = run(compiler, PROBE, timeout, check=True, env=env)
    if error:
        raise ToolError(f"{name} fails the checker's probe: {printable(error.strip())}")


def splice(program, place, text):
    """`program` with `text` between the two positions of `place`."""
    source = program.encode(**RAW)
    start, end = place["start"]["offset"], place["end"]["offset"]
    return (source[:start] + text.encode(**RAW) + source[end:]).decode(**RAW)


def fill(program, hole, filling):
    # Without the spaces, the filling of `g?` or `x-?` would join its neighbour.
    return splice(program, hole, f" {filling} ")


def try_filling(compiler, program, hole, noted, filling, timeout):
    """What the compiler says of the filling. Dead code is allowed only for a
    `noted` report."""
    filled = fill(program, hole, filling)
    accepted, error = verdict(compiler, filled, timeout)
    allowed = (not accepted and noted
               and verdict(compiler, filled, timeout, "-allow_dead_code")[0] is True)
    return Try(FILLED, filling, accepted, error, allowed)


def try_edits(compiler, program, before, after, timeout):
    """What the compiler says of the guard that each report suggests."""
    names = {}
    for name, report in (("base", before), ("new", after)):
        edit = ((report or {}).get("guard") or {}).get("replacement")
        if edit:
            names.setdefault(json.dumps(edit, sort_keys=True), []).append(name)
    tried = []
    for key, sides in names.items():
        edit = json.loads(key)
        accepted, error = verdict(compiler, splice(program, edit, edit["text"]), timeout)
        tried.append(Try(NEW_EDIT if "new" in sides else BASE_EDIT,
                         f"{' and '.join(sides)} edit `{edit['text']}`", accepted, error))
    return tried


def is_expression(*reports):
    """Whether the reports show that the hole stands for an expression."""
    reports = [r for r in reports if r]
    return (any(r["status"] == "goal" for r in reports)
            and not any(r.get("guard") or r.get("split") for r in reports))


def compare(base, new, program, timeout, check):
    """None when neither compiler reports a hole. Otherwise the program; for each
    changed hole, both reports and what was tried in it; both errors of the
    program itself when they differ; and the undefined name for which both
    compilers leave every hole unsolved."""
    results = [run(compiler, program, timeout, check) for compiler in (base, new)]
    reports = [{h["start"]["offset"]: h for h in holes or ()} for holes, _ in results]
    if not any(reports):
        return None
    changed = []
    for offset in sorted(reports[0].keys() | reports[1].keys()):
        before, after = (side.get(offset) for side in reports)
        if before == after:
            continue
        if is_expression(before, after):
            noted = "unreachable" in (after or {}).get("incomplete", "")
            tried = [try_filling(new, program, after or before, noted, f, timeout)
                     for f in FILLINGS]
        else:
            tried = try_edits(new, program, before, after, timeout)
        changed.append((before, after, tried))
    errors = [error for _, error in results]
    if errors[0] != errors[1]:
        return program, changed, errors, None
    undefined = UNDEFINED.search(errors[0])
    solved = any(h["status"] != "unsolved" for side in reports for h in side.values())
    return program, changed, None, undefined[0] if undefined and not solved else None


def differences(base, new, text, prelude, timeout, check):
    """The result of `compare` for `text`, or None when no reading of it has a
    hole report."""
    results = [r for r in (compare(base, new, p, timeout, check)
                           for p in candidates(text, prelude)) if r]
    # The first of the readings that differ most, or else one that shows something.
    return max(results, key=lambda r: (bool(r[1] or r[2]), len(r[1]), r[3] is None), default=None)


def show(report, other):
    """The fields of `report` that `other` lacks or states differently."""
    if report is None:
        return "no report"
    return printable(json.dumps({k: v for k, v in report.items() if (other or {}).get(k) != v},
                                ensure_ascii=False))


def print_difference(number, prelude, program, changed, errors, _):
    print(f"=== program {number} ".ljust(72, "="))
    print(printable(program.removeprefix(prelude)))
    skipped = prelude.count("\n") if program.startswith(prelude) else 0
    for before, after, tried in changed:
        at = (after or before)["start"]
        print(f"-- hole at line {at['line'] - skipped}, column {at['col']}")
        print(f"   base: {show(before, after)}")
        print(f"   new:  {show(after, before)}")
        if not tried:
            print("   not filled")
        for _, text, accepted, error, allowed in tried:
            answer = {True: "type-checks", False: "refused: ", None: "no verdict: "}[accepted]
            print(f"   {printable(text)}: {answer}{printable(error)}"
                  f"{' (type-checks with -allow_dead_code)' if allowed else ''}")
    if errors:
        print(f"-- error, base: {printable(errors[0]) or 'none'}")
        print(f"-- error, new:  {printable(errors[1]) or 'none'}")


def print_tally(different):
    """Count what was tried in the changed holes of the programs `different`, which
    `print_difference` numbers from 1."""
    holes = [(number, tried) for number, (_, changed, *_) in enumerate(different, 1)
             for _, _, tried in changed]

    def programs(numbers):
        names = list(map(str, dict.fromkeys(numbers)))
        return f"in program{'s' * (len(names) > 1)} {', '.join(names)}"

    for kind in (FILLED, NEW_EDIT, BASE_EDIT):
        tries = [(number, one) for number, tried in holes for one in tried if one.kind == kind]
        if not tries:
            continue
        counts = Counter(one.accepted for _, one in tries)
        print(f"{kind}: {len(tries)} tried, {counts[True]} type-check, {counts[False]} refused, "
              f"{counts[None]} without a verdict")
        for answer, name in ((False, "refused"), (None, "without a verdict")):
            if counts[answer]:
                print(f"  {name} {programs(number for number, one in tries if one.accepted is answer)}")
            allowed = [number for number, one in tries if one.accepted is answer and one.allowed]
            if allowed:
                print(f"    {len(allowed)} of them type-check when tried again with -allow_dead_code, "
                      f"{programs(allowed)}")
        if kind == FILLED and counts[False]:
            print("  A refusal can agree with the report. It contradicts only a report that admits "
                  "the filling.")
    unfilled = [number for number, tried in holes if not tried]
    if unfilled:
        print(f"Holes not filled: {len(unfilled)}, {programs(unfilled)}")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("base", type=os.path.abspath)
    parser.add_argument("new", type=os.path.abspath)
    parser.add_argument("--check", action="store_true",
                        help="make the hole reports with the checker on")
    parser.add_argument("--source", type=Path, action="append",
                        help="read this file instead of the default ones (repeatable)")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--timeout", type=float, default=20, help="seconds for each run")
    parser.add_argument("--verbose", action="store_true",
                        help="also list the strings that showed nothing")
    args = parser.parse_args(argv)
    try:
        if args.check:
            require_checker("BASE", args.base, args.timeout)
            require_checker("NEW", args.new, args.timeout)
        prelude = read_prelude()
        texts = hole_strings(*(args.source or SOURCES))
        with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
            results = list(pool.map(
                lambda text: differences(args.base, args.new, text, prelude,
                                         args.timeout, args.check),
                texts))
    except (OSError, ToolError) as exc:
        print(f"diff_hole_reports: {exc}", file=sys.stderr)
        return 2
    unused = [text for text, result in zip(texts, results) if result is None]
    different = [result for result in results if result and (result[1] or result[2])]
    undefined = [(text, result[3]) for text, result in zip(texts, results)
                 if result and result[3] and not (result[1] or result[2])]
    compared = len(texts) - len(unused) - len(undefined)
    for number, result in enumerate(different, 1):
        print_difference(number, prelude, *result)
    if args.verbose:
        for text in unused:
            print(f"no program: {text!r}")
        for text, error in undefined:
            print(f"undefined name: {text!r}: {printable(error)}")
    print_tally(different)
    print(f"{len(different)} of {compared} programs differ; "
          f"{len(unused)} strings with a `?` gave no program; "
          f"{len(undefined)} use an undefined name")
    if not compared:
        return 2
    return 1 if different else 0


if __name__ == "__main__":
    sys.exit(main())

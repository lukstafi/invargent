#!/usr/bin/env python3
"""Compare the hole reports that two InvarGenT compilers give for the test suite's programs.

    python3 tools/diff_hole_reports.py BASE NEW [--check] [--source FILE] [--jobs N]

BASE and NEW are compiler executables. The programs are the strings of FILE that
hold a `?`. Without `--source`, they are those of `src/InvarGenTTest.ml` and
`src/HoleFillTest.ml`. The option can be repeated. For each hole whose report
changed, the tool prints the fields that differ, puts each of `FILLINGS` in the
hole and prints which of them NEW type-checks.

A report with the field `incomplete` says that a filling can meet its
requirements and still make an arm unreachable. When NEW gives such a report, the
tool tries a refused filling again with `-allow_dead_code`, and says so when it
then type-checks. Any other refusal has to show in the report's goal or
requirements.

The compilers run with `-no_check`. With `--check`, they make the hole reports
with the checker on, which needs `z3` on `PATH`. Only then can a report say that
a guard hole needs no guard when a branch defines its own recursive function.
The fillings are type-checked with the checker off in both cases.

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
prints the one with the most changed holes. It lists the strings for which
neither compiler reports a hole with `--verbose` and always counts them, so that
a string it could not use never passes for an unchanged report.

What it does not do: fill a guard hole or a case split, fill two holes at once,
or judge which report is right. It fills a hole only if one of the reports has a
goal and neither has a guard or a split. A report without a goal does not say
what kind of hole it is about, so the tool then says that it filled nothing. A program that exceeds the time limit counts as
one with no report.

Exit codes:
  0  no report differs
  1  some report differs
  2  usage or I/O error, or no program found
"""

import argparse
import concurrent.futures
import functools
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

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

# Some programs of the suite are not valid UTF-8 on purpose, so their bytes pass
# through unchanged.
RAW = {"encoding": "utf-8", "errors": "surrogateescape"}


class ToolError(Exception):
    pass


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


def run(compiler, program, timeout, check=False, options=()):
    """The program's hole reports, and the errors beside them. The reports are
    None when the compiler gives none, and the errors are empty when all but
    the holes type-checks."""
    with tempfile.TemporaryDirectory(prefix="invargent-holes-") as scratch:
        Path(scratch, "p.gadt").write_bytes((program + "\n").encode(**RAW))
        try:
            proc = subprocess.run(
                [compiler, *([] if check else ["-no_check"]), *options,
                 "-no_sig", "-no_ml", "-holes_json", "p.gadt"],
                cwd=scratch, capture_output=True, timeout=timeout, **RAW)
        except subprocess.TimeoutExpired:
            return None, f"no answer in {timeout} s"
    holes = json.loads(proc.stdout)["holes"] if proc.stdout.startswith("{") else None
    # Without reports, the compiler prints most errors to standard output.
    messages = proc.stderr if holes is not None else proc.stdout + proc.stderr
    errors = [line for line in messages.splitlines()
              if not re.match(r"InvarGenT: \d+ typed holes?;", line)]
    # Exit status 1 with reports says that only the holes are missing.
    if proc.returncode == 0 or (proc.returncode == 1 and holes is not None):
        return holes, ""
    return holes, "\n".join(errors) or f"exit status {proc.returncode}"


def require_checker(name, compiler, timeout):
    """Refuse a compiler whose checker does not work. Two such compilers would
    seem to agree."""
    _, error = run(compiler, PROBE, timeout, check=True)
    if error:
        raise ToolError(f"{name} fails the checker's probe: {printable(error.strip())}")


def fill(program, hole, filling):
    text = program.encode(**RAW)
    start, end = hole["start"]["offset"], hole["end"]["offset"]
    # Without the spaces, the filling of `g?` or `x-?` would join its neighbour.
    return (text[:start] + f" {filling} ".encode() + text[end:]).decode(**RAW)


def try_filling(compiler, program, hole, noted, filling, timeout):
    """The filling, the error that it gives, and whether it type-checks with
    dead code allowed, which is tried only for a `noted` report."""
    filled = fill(program, hole, filling)
    error = run(compiler, filled, timeout)[1]
    allowed = (error != "" and noted
               and run(compiler, filled, timeout, options=["-allow_dead_code"])[1] == "")
    return filling, error, allowed


def is_expression(*reports):
    """Whether the reports show that the hole stands for an expression."""
    reports = [r for r in reports if r]
    return (any(r["status"] == "goal" for r in reports)
            and not any(r.get("guard") or r.get("split") for r in reports))


def compare(base, new, program, timeout, check):
    """None when neither compiler reports a hole. Otherwise the program; for each
    changed hole, both reports and the errors of its fillings; and both errors
    of the program itself when they differ."""
    results = [run(compiler, program, timeout, check) for compiler in (base, new)]
    reports = [{h["start"]["offset"]: h for h in holes or ()} for holes, _ in results]
    if not any(reports):
        return None
    changed = []
    for offset in sorted(reports[0].keys() | reports[1].keys()):
        before, after = (side.get(offset) for side in reports)
        if before == after:
            continue
        fillings = None
        if is_expression(before, after):
            noted = "incomplete" in (after or {})
            fillings = [try_filling(new, program, after or before, noted, f, timeout)
                        for f in FILLINGS]
        changed.append((before, after, fillings))
    errors = [error for _, error in results]
    return program, changed, errors if errors[0] != errors[1] else None


def differences(base, new, text, prelude, timeout, check):
    """The result of `compare` for `text`, or None when no reading of it has a
    hole report."""
    results = [r for r in (compare(base, new, p, timeout, check)
                           for p in candidates(text, prelude)) if r]
    # The first of the readings that differ most.
    return max(results, key=lambda r: (bool(r[1] or r[2]), len(r[1])), default=None)


def show(report, other):
    """The fields of `report` that `other` lacks or states differently."""
    if report is None:
        return "no report"
    return printable(json.dumps({k: v for k, v in report.items() if (other or {}).get(k) != v},
                                ensure_ascii=False))


def print_difference(prelude, program, changed, errors):
    print("=" * 72)
    print(printable(program.removeprefix(prelude)))
    skipped = prelude.count("\n") if program.startswith(prelude) else 0
    for before, after, fillings in changed:
        at = (after or before)["start"]
        print(f"-- hole at line {at['line'] - skipped}, column {at['col']}")
        print(f"   base: {show(before, after)}")
        print(f"   new:  {show(after, before)}")
        if fillings is None:
            print("   not filled")
        for filling, error, allowed in fillings or ():
            # The message follows its location.
            lines = [line for line in error.splitlines() if not line.startswith("File ")]
            verdict = "refused: " + printable((lines or [error])[0]) if error else "type-checks"
            print(f"   {filling}: {verdict}"
                  f"{' (type-checks with -allow_dead_code)' if allowed else ''}")
    if errors:
        print(f"-- error, base: {printable(errors[0]) or 'none'}")
        print(f"-- error, new:  {printable(errors[1]) or 'none'}")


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
                        help="also list the strings that gave no program")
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
    found = [result for result in results if result is not None]
    different = [result for result in found if result[1] or result[2]]
    for result in different:
        print_difference(prelude, *result)
    if args.verbose:
        for text in unused:
            print(f"no program: {text!r}")
    print(f"{len(different)} of {len(found)} programs differ; "
          f"{len(unused)} strings with a `?` gave no program")
    if not found:
        return 2
    return 1 if different else 0


if __name__ == "__main__":
    sys.exit(main())

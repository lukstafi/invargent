#!/usr/bin/env python3
"""Run the programs that need -auto without it, under the limits of the evaluation.

Build the compiler revision that the trusted results.csv names. Run it once on
each row of results.csv with -auto in its flags, without that option, with the
command of the evaluation and the inference limit that results.csv records.

The table records the outcome of each run as results.csv does: accepts, rejects
with the kind of the rejection, checker rejects, or timeout. A run that a signal
kills, or whose checker fails without a verdict, has no outcome. Neither has a
search that fails without "No answer in" or "Contradiction in", as after an
internal error. A changed fixture is refused too. The other programs still run,
and the script then exits 1 without a table.

The table goes to stdout. The scratch parent must be an existing directory. All
files go under a fresh private subdirectory at absent paths. No existing
destination, link, special file or descriptor path is supported.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
from pathlib import Path
import re
import sys
import tempfile

import evaluate as ev
from pre_witness import refuse_mismatches
from quantified_queries import RESULTS, build


COLUMNS = ("program", "tier", "outcome", "rejection_kind", "seconds", "detail",
           "flags", "fixture_sha256")


def outcome(status, out):
    """Return a run's outcome, the kind of a rejection, and its first diagnostic."""
    if status is None:
        return "timeout", "", ""
    if status == 0:
        return "accepts", "", ""
    headline, checker_verdict = ev.checker_failure(out)
    if status < 0 or (headline is not None and checker_verdict is None):
        raise ValueError(f"exit {status} without a verdict: {out}")
    if headline is not None:
        return "checker rejects", "", headline
    kind = ev.classify_rejection(out)
    if kind == "search_failure" and not re.search("^(No answer|Contradiction) in ", out, re.M):
        raise ValueError(f"exit {status} without an answer of the search: {out}")
    return "rejects", kind, ev.rejection_detail(out)


def attempt(compiler, source, scratch, row, limit, args):
    """Return a program's row, or its failure, which must not cancel the other programs."""
    name = row["program"]
    flags = [flag for flag in row["flags"].split() if flag != "-auto"]
    work = scratch / name
    work.mkdir()
    gadt = work / f"{name}.gadt"
    gadt.write_bytes((source / "examples" / gadt.name).read_bytes())
    try:
        refuse_mismatches("the run differs from results.csv", [
            ("fixture", row["fixture_sha256"], ev.file_sha256(gadt))])
        cmd = ev.checked_invargent_cmd(
            compiler, ["-horn", name + ".smt2", "-time"], flags, gadt.name, args)
        status, out, seconds = ev.run(cmd, limit, cwd=work)
        result = outcome(status, out)
    except (OSError, ValueError) as error:
        return ValueError(f"{name}: {error}")
    return dict(zip(COLUMNS, (name, row["tier"], *result[:2], "%.2f" % seconds, result[2],
                              " ".join(flags), row["fixture_sha256"])))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scratch", type=Path)
    parser.add_argument("--jobs", type=int, default=2, help="programs run at once (default 2)")
    args = parser.parse_args()
    header, _, rows = ev.read_csv_with_header(RESULTS, strict=True)
    meta = ev.parse_header_meta(header)
    limit = int(re.match(r"InvarGenT ([0-9]+) s per program, ", meta["limits"])[1])
    checker = ev.format_checker_limit(ev.effective_check_timeout(args))
    refuse_mismatches("the runs require the recorded versions and checker limit", [
        ("OCaml", meta["ocaml"], ev.first_line(["ocamlopt", "-version"])),
        ("Z3", ev.z3_version(meta["z3"]), ev.z3_version(ev.first_line(["z3", "--version"]))),
        ("checker limit", checker if checker in meta["limits"] else meta["limits"], checker)])
    scratch = Path(tempfile.mkdtemp(prefix="default-", dir=args.scratch.resolve()))
    source, compiler = build(scratch, meta["invargent"])
    selected = [row for row in rows if "-auto" in row["flags"].split()]
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        found = list(pool.map(
            lambda row: attempt(compiler, source, scratch, row, limit, args), selected))
    failures = [row for row in found if isinstance(row, Exception)]
    if failures:
        for failure in failures:
            print(failure, file=sys.stderr)
        parser.exit(1, f"No table: {len(failures)} of {len(found)} programs failed\n")
    for line in (*ev.toolchain(compiler=compiler, revision=meta["invargent"],
                               profile=ev.MEASURED_PROFILE),
                 f"programs: {len(found)}",
                 f"limits: InvarGenT {limit} s per program, {checker}, {args.jobs} jobs"):
        print("# " + line)
    writer = csv.DictWriter(sys.stdout, COLUMNS, lineterminator="\n")
    writer.writeheader()
    writer.writerows(found)


if __name__ == "__main__":
    main()

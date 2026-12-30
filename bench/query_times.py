#!/usr/bin/env python3
"""Time each solver query of the two programs whose checks take longest.

Build the compiler revision that the trusted results.csv names, and run it on
the two accepted programs with the largest checker_time, with -check_log. Then
send each log to a new solver process again, REPEATS times and one at a time.
A query's time runs from its "(push 1)" to its last answer, and the table has the
medians in the order of the log. The times leave out the start of the solver and
the checker's own work, which checker_time includes.

The fixture, signature and number of obligations must be those of results.csv. The
log must have the queries that -time reports, and the solver must give the answers
of the log each time. Else the script exits 1 without a table. The load line has
the average load of one minute before and after the replays. Take the times on a
machine that runs nothing else.

Read only the log that this compiler writes: one command or answer on each line,
an answer after "; -> ", and no nested query.

The table goes to stdout. The scratch parent must be an existing directory. All
files go under a fresh private subdirectory at absent paths. No existing
destination, link, special file or descriptor path is supported.
"""

import argparse
import csv
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time

import evaluate as ev
from pre_witness import refuse_mismatches
from quantified_queries import RESULTS, build
from witness_queries import count_queries


REPEATS = 5
COLUMNS = ("program", "queries", "quantified", "query_ms", "flags", "fixture_sha256")


def replay(log):
    """Send a solver log to a new solver. Return the time of each query in ms."""
    lines = [line for line in log.splitlines() if line]
    queries, start = [], None
    with subprocess.Popen(["z3", "-in"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          text=True) as solver:
        def ask(command):
            solver.stdin.write(command + "\n")
            solver.stdin.flush()
            return solver.stdout.readline().strip()

        for line, after in zip(lines, [*lines[1:], ""]):
            if line.startswith("; -> "):
                continue
            if line == "(push 1)":
                # The solver must have read the earlier commands when the time starts.
                if ask('(echo "ready")') != "ready":
                    raise ValueError("the solver did not answer")
                start = time.perf_counter()
            if not after.startswith("; -> "):
                solver.stdin.write(line + "\n")
            else:
                answer = ask(line)
                if answer != after.removeprefix("; -> "):
                    raise ValueError(f"the solver answered {answer!r} after {after!r} in the log")
                end = time.perf_counter()
            if line == "(pop 1)":
                queries.append(1000 * (end - start))
    return queries


def measure(compiler, source, scratch, row, args):
    """Return a program's row."""
    name = row["program"]
    work = scratch / name
    work.mkdir()
    gadt = work / f"{name}.gadt"
    gadt.write_bytes((source / "examples" / gadt.name).read_bytes())
    # Without the -horn of the evaluation, whose own check would enter the log too.
    status, out, _ = ev.run(
        ev.checked_invargent_cmd(compiler, ["-time", "-check_log", "log.smt2"],
                                 row["flags"].split(), gadt.name, args), 600, cwd=work)
    if status != 0:
        raise ValueError(f"{name}: accepted in results.csv, but exit {status}: {out}")
    summary = ev.checker_timing(out)
    signature = ev.normalize(gadt.with_suffix(".gadti").read_text(encoding="utf-8"))
    log = (work / "log.smt2").read_text(encoding="utf-8")
    counts = count_queries(log)
    refuse_mismatches(f"{name}: the run differs from results.csv or from its log", [
        ("fixture", row["fixture_sha256"], ev.file_sha256(gadt)),
        ("signature", row["signature_sha256"], ev.signature_sha256(signature)),
        ("obligations", row["obligations"], summary["obligations"]),
        ("queries", tuple(int(summary[k]) for k in ("queries", "quantified")), counts)])
    medians = map(statistics.median, zip(*(replay(log) for _ in range(REPEATS))))
    return dict(zip(COLUMNS, (name, *counts, " ".join("%.1f" % ms for ms in medians),
                              row["flags"], row["fixture_sha256"])))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scratch", type=Path)
    args = parser.parse_args()
    header, _, rows = ev.read_csv_with_header(RESULTS, strict=True)
    meta = ev.parse_header_meta(header)
    limit = ev.format_checker_limit(ev.effective_check_timeout(args))
    refuse_mismatches("the times require the versions and checker limit of results.csv", [
        ("OCaml", meta["ocaml"], ev.first_line(["ocamlopt", "-version"])),
        ("Z3", ev.z3_version(meta["z3"]), ev.z3_version(ev.first_line(["z3", "--version"]))),
        ("checker limit", limit if limit in meta["limits"] else meta["limits"], limit)])
    scratch = Path(tempfile.mkdtemp(prefix="times-", dir=args.scratch.resolve()))
    source, compiler = build(scratch, meta["invargent"])
    slowest = sorted((row for row in rows if row["invargent"] == "accepts"),
                     key=lambda row: (-float(row["checker_time"]), row["program"]))[:2]
    before = os.getloadavg()[0]
    try:
        found = [measure(compiler, source, scratch, row, args) for row in slowest]
    except (OSError, ValueError, ev.ToolError) as error:
        parser.exit(1, f"No table: {error}\n")
    for line in (*ev.toolchain(compiler=compiler, revision=meta["invargent"],
                               profile=ev.MEASURED_PROFILE),
                 f"programs: {len(slowest)}",
                 f"limits: {limit}",
                 f"repeats: {REPEATS}",
                 "load: %.2f before, %.2f after" % (before, os.getloadavg()[0])):
        print("# " + line)
    writer = csv.DictWriter(sys.stdout, COLUMNS, lineterminator="\n")
    writer.writeheader()
    writer.writerows(found)


if __name__ == "__main__":
    main()

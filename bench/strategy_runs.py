#!/usr/bin/env python3
"""Make one of two small tables about the proposal strategies, to go with ablation.csv.

`checked` runs each program of results.csv once with the checker on and records
the strategies that the run reaches. The ablation runs without the checker, so
it cannot reach a strategy that starts after a refuted answer. As in the
ablation, a row with -auto runs with the settings that won.

`limits` runs limit_result_keys without the checker, as the ablation does. It
runs with both numeric retries on and with each of them off, under the default
limits, under a smaller limit for one numeric search and under a larger limit
on the work of all attempts together. It reads the work of each attempt from
the lines of -trace. The work is a count of steps, so it does not depend on
the machine.

The script builds the compiler revision that the trusted results.csv names. It
uses the inference limit of that table. In both tables, a run is a failure if
its fixture differs from that of results.csv, or if it accepts the program with
another signature.

In `checked`, a run is also a failure if its verdict differs from results.csv.
`limits` does not compare verdicts: without one of the retries the program can
be rejected, and the table records that. A run is a failure there if it reaches
the time limit or if an attempt ends in another way than "failed" or
"converged", because the work of each attempt would then be wrong.

After a failure the other runs still finish, and the script then exits 1
without a table.

The table goes to stdout. The scratch parent must be an existing directory. All
files go under a fresh private subdirectory at absent paths. No existing
destination, link, special file or descriptor path is supported.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
from pathlib import Path
import re
import statistics
import sys
import tempfile

import evaluate as ev
from default_search import outcome
from pre_witness import refuse_mismatches
from quantified_queries import RESULTS, build


PROGRAM = "limit_result_keys"
RETRIES = ("", "fixed_for_retry", "unsplit_retry")
OPTIONS = ("", "-num_abduction_timeout 40", "-guard_abduction_work 80000000")
CHECKED = ("program", "outcome", "reached", "flags", "fixture_sha256")
LIMITS = ("program", "disabled", "options", "outcome", "detail", "signature_sha256",
          "work", "failed_attempts", "median_failed_work", "fixture_sha256")
# A line "TRACE solve retry=…" starts an attempt. Every other one ends an attempt.
END = re.compile(r"^TRACE solve (?!retry=).*$", re.M)
ATTEMPT = re.compile(r"TRACE solve (failed|converged) pass=[0-9]+ guard_work=([0-9]+) t=[0-9.]+s")


def failed_work(out):
    """Return the work of all attempts and a list with the work of each failed one."""
    done, failed = 0, []
    for line in END.findall(out):
        attempt = ATTEMPT.fullmatch(line)
        if not attempt:
            raise ValueError(f"an attempt with another end: {line}")
        end, total = attempt.groups()
        if end == "failed":
            failed.append(int(total) - done)
        done = int(total)
    return done, failed


def execute(source, scratch, row, label, command, limit):
    """Run `command` on a private copy of the row's program, and return its result."""
    work = scratch / label
    work.mkdir()
    gadt = work / (row["program"] + ".gadt")
    gadt.write_bytes((source / "examples" / gadt.name).read_bytes())
    refuse_mismatches("the run differs from results.csv", [
        ("fixture", row["fixture_sha256"], ev.file_sha256(gadt))])
    status, out, _ = ev.run([*command, gadt.name], limit, cwd=work)
    result, _, detail = outcome(status, out)
    signature = ""
    if result == "accepts":
        signature = ev.signature_sha256(ev.normalize(ev.read_text(gadt.with_suffix(".gadti"))))
        refuse_mismatches("the run differs from results.csv", [
            ("signature", row["signature_sha256"], signature)])
    return result, detail, signature, out


def checked(compiler, source, scratch, rows, limit, args):
    def run(row):
        flags = ev.winning_flags(row)
        command = ev.checked_invargent_cmd(compiler, ["-reached"], flags, "", args)[:-1]
        result, _, _, out = execute(source, scratch, row, row["program"], command, limit)
        refuse_mismatches("the run differs from results.csv", [
            ("verdict", row["invargent"], result)])
        reached = ev.REACHED.findall(out)
        if len(reached) != 1:
            raise ValueError(f"expected one list of strategies, found {len(reached)}")
        return dict(zip(CHECKED, (row["program"], result, reached[0], " ".join(flags),
                                  row["fixture_sha256"])))
    return CHECKED, [(row["program"], run, row) for row in rows]


def limits(compiler, source, scratch, rows, limit, args):
    row, = [row for row in rows if row["program"] == PROGRAM]

    def run(cell):
        disabled, options = cell
        command = [compiler, *ev.ABLATION_FLAGS, "-trace", *row["flags"].split(),
                   *options.split(), *ev.ablation_variant_flags([disabled] if disabled else [])]
        label = f"{RETRIES.index(disabled)}-{OPTIONS.index(options)}"
        result, detail, signature, out = execute(source, scratch, row, label, command, limit)
        if result == "timeout":
            raise ValueError("the run reached the time limit")
        work, failed = failed_work(out)
        if not failed:
            raise ValueError("the trace has no failed attempt")
        return dict(zip(LIMITS, (PROGRAM, disabled, options, result, detail, signature, work,
                                 len(failed), int(statistics.median(failed)),
                                 row["fixture_sha256"])))
    return LIMITS, [(f"{PROGRAM} {cell}", run, cell)
                    for cell in ((d, o) for o in OPTIONS for d in RETRIES)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", choices=("checked", "limits"))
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
    scratch = Path(tempfile.mkdtemp(prefix="strategy-", dir=args.scratch.resolve()))
    source, compiler = build(scratch, meta["invargent"])
    make = {"checked": checked, "limits": limits}[args.table]
    columns, runs = make(compiler, source, scratch, rows, limit, args)

    def attempt(job):
        """Return a run's failure, which must not cancel the other runs."""
        name, run, item = job
        try:
            return run(item)
        except (OSError, ValueError) as error:
            return ValueError(f"{name}: {error}")
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        found = list(pool.map(attempt, runs))
    failures = [result for result in found if isinstance(result, Exception)]
    if failures:
        for failure in failures:
            print(failure, file=sys.stderr)
        parser.exit(1, f"No table: {len(failures)} of {len(found)} runs failed\n")
    mode = checker if args.table == "checked" else "no checker"
    for line in (*ev.toolchain(compiler=compiler, revision=meta["invargent"],
                               profile=ev.MEASURED_PROFILE),
                 f"runs: {len(found)}",
                 f"limits: InvarGenT {limit} s per run, {mode}, {args.jobs} jobs"):
        print("# " + line)
    writer = csv.DictWriter(sys.stdout, columns, lineterminator="\n")
    writer.writeheader()
    writer.writerows(found)


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Count the solver queries that keep a quantifier, for the accepted programs of results.csv.

Build the compiler revision that the trusted results.csv names and run it once
on each accepted row, with the row's flags and the command of the evaluation.
The rows of results.csv must be those of bench/programs.tsv at that revision, by
name and flags, so the results of a selection are refused.

Read only the compiler's one -time summary and, on an -auto row, its one line of
winning settings. The counts cover every candidate that the checker saw in the
run, also those that the search later discarded. After -auto, they cover the
winning attempt.

A program fails if the compiler does not accept it within 600 s, or if its
fixture, signature, number of obligations or winning settings differ from
results.csv. The other programs still run. Every failure goes to stderr, and
the script then exits 1 without a table.

The table goes to stdout after all programs passed. The scratch parent must be
an existing directory. All files go under a fresh private subdirectory at absent
paths. No existing destination, link, special file or descriptor path is
supported.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import evaluate as ev
from pre_witness import git, refuse_mismatches


RESULTS = Path(ev.ROOT) / "bench/results/results.csv"
COLUMNS = ("program", "obligations", "queries", "quantified", "flags", "fixture_sha256")


def count(compiler, source, scratch, row, args):
    name, flags = row["program"], row["flags"].split()
    if (not re.fullmatch(r"[a-zA-Z0-9_]+", name) or "-no_check" in flags
            or row["checker_verdict"] != "accepted"):
        raise ValueError(f"expected a checked program for {name!r}")
    work = scratch / name
    work.mkdir()
    gadt = name + ".gadt"
    (work / gadt).write_bytes((source / "examples" / gadt).read_bytes())
    cmd = ev.checked_invargent_cmd(
        compiler, ["-horn", name + ".smt2", "-time"], flags, gadt, args)
    proc = subprocess.run(["timeout", "-k", "5", "600", *cmd], cwd=work, capture_output=True)
    out = ev.join_output(ev.decode_output(proc.stdout), ev.decode_output(proc.stderr))
    if proc.returncode != 0:
        raise ValueError(f"{name}: accepted in results.csv, but exit {proc.returncode}: {out}")
    try:
        summary = ev.checker_timing(out)
        won = ev.auto_winner(out) if "-auto" in flags else ("", "")
    except ev.ToolError as error:
        raise ValueError(f"{name}: {error}") from error
    if summary["quantified"] is None:
        raise ValueError(f"{name}: the compiler does not count quantified queries")
    signature = ev.normalize((work / (name + ".gadti")).read_text(encoding="utf-8"))
    refuse_mismatches(f"{name}: the run differs from results.csv", [
        ("fixture", row["fixture_sha256"], ev.file_sha256(work / gadt)),
        ("signature", row["signature_sha256"], ev.signature_sha256(signature)),
        ("obligations", row["obligations"], summary["obligations"]),
        ("winning settings", (row["auto_settings"], row["auto_attempt"]), won)])
    # The row has columns named queries and quantified too, which count Horn clauses.
    return {**row, **summary.groupdict()}


def attempt(*run):
    """Return a program's failure, so that it does not cancel the other programs."""
    try:
        return count(*run)
    except (OSError, ValueError) as error:
        return error


def build(scratch, revision):
    source = scratch / "source"
    source.mkdir()
    archive = scratch / "source.tar"
    git("archive", f"--output={archive}", revision)
    subprocess.run(["tar", "-xf", archive, "-C", source], check=True)
    ev.dune_build("src/Main.exe", root=source, profile=ev.MEASURED_PROFILE,
                  stdout=sys.stderr, check=True)
    return source, source / "_build/default/src/Main.exe"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scratch", type=Path)
    parser.add_argument("--jobs", type=int, default=2, help="programs run at once (default 2)")
    args = parser.parse_args()
    header, _, rows = ev.read_csv_with_header(RESULTS, strict=True)
    meta = ev.parse_header_meta(header)
    revision = meta["invargent"]
    if not re.fullmatch("[0-9a-f]{40}", revision):
        parser.error(f"results.csv must name a clean compiler commit, not {revision!r}")
    limit = ev.format_checker_limit(ev.effective_check_timeout(args))
    refuse_mismatches("the count requires the recorded versions and checker limit", [
        ("OCaml", meta["ocaml"], ev.first_line(["ocamlopt", "-version"])),
        ("Z3", ev.z3_version(meta["z3"]), ev.z3_version(ev.first_line(["z3", "--version"]))),
        # The header lists the checker limit among others.
        ("checker limit", limit if limit in meta["limits"] else meta["limits"], limit)])
    scratch = Path(tempfile.mkdtemp(prefix="quantified-", dir=args.scratch.resolve()))
    source, compiler = build(scratch, revision)
    manifest = [(name, ev.normalize_flags(flags))
                for name, _, flags, *_ in ev.load_programs(source / "bench/programs.tsv")]
    measured = [(row["program"], ev.normalize_flags(row["flags"])) for row in rows]
    if sorted(manifest) != sorted(measured):
        differ = sorted({name for name, _ in set(manifest) ^ set(measured)})
        parser.exit(1, f"No table: results.csv has {len(measured)} rows for the {len(manifest)} "
                       f"programs of the manifest. Programs that differ: {', '.join(differ)}\n")
    accepted = [row for row in rows if row["invargent"] == "accepts"]
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        counts = list(pool.map(
            lambda row: attempt(compiler, source, scratch, row, args), accepted))
    failures = [result for result in counts if isinstance(result, Exception)]
    if failures:
        for failure in failures:
            print(failure, file=sys.stderr)
        parser.exit(1, f"No table: {len(failures)} of {len(accepted)} programs failed\n")
    for line in (*ev.toolchain(compiler=compiler, revision=revision, profile=ev.MEASURED_PROFILE),
                 f"programs: {len(counts)}", f"limits: 600 s per compiler run, {limit}"):
        print("# " + line)
    writer = csv.DictWriter(sys.stdout, COLUMNS, extrasaction="ignore", lineterminator="\n")
    writer.writeheader()
    writer.writerows(counts)


if __name__ == "__main__":
    main()

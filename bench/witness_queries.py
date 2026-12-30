#!/usr/bin/env python3
"""Count the queries that keep a quantifier before and after the certificate had witnesses.

BEFORE is the parent of AFTER, the merge that added the witnesses. Both have the
same benchmark set, fixtures and default checker limits. Build both, and run each
on every program of the set with the program's flags.

Read a program's queries from -check_log, because neither compiler reports the
count. A query is the text from "(push 1)" to "(pop 1)", and it keeps a quantifier
if this text has a "(forall" or "(exists". A log with other text of that kind, or
with an open query, is refused. The columns of a compiler that does not accept the
program within 180 s stay empty, because its log can stop early.

A run fails if it ends in another way than acceptance, a rejection of the program
or the time limit. A rejection names a place in the program on the first line of
the output. A missing file or a failed solver gives the same exit status without
one. A program also fails if the compilers infer different types for it. After a
failure, the script exits 1 without a table.

The table goes to stdout. The scratch parent must be an existing directory. All
files go under a fresh private subdirectory at absent paths. No existing
destination, link, special file or descriptor path is supported.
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
from pre_witness import refuse_mismatches
from quantified_queries import RESULTS, build


BEFORE = "c5e7fb8e04b39e29575e1aea4b002eef44744186"
AFTER = "72d7d32c89ab0e1555683e865096d3a5b3026dcb"
TIMEOUT = 180
COLUMNS = ("program", "before", "queries_before", "quantified_before",
           "after", "queries_after", "quantified_after", "flags", "fixture_sha256")
QUERY = re.compile(r"^\(push 1\)$(.*?)^\(pop 1\)$", re.M | re.S)
QUANTIFIER = re.compile(r"\((?:forall|exists)\b")


def count_queries(log):
    """Return the number of queries in a solver log, and of those with a quantifier."""
    rest, queries = QUERY.sub("", log), QUERY.findall(log)
    if QUANTIFIER.search(rest) or any("(push" in text or "(pop" in text
                                      for text in (rest, *queries)):
        raise ValueError("the solver log has an open query or a quantifier outside the queries")
    return len(queries), sum(bool(QUANTIFIER.search(query)) for query in queries)


def run(compiler, fixture, work, flags):
    """Return the outcome, the counts and the inferred interface of one compiler run."""
    work.mkdir(parents=True)
    (work / fixture.name).write_bytes(fixture.read_bytes())
    proc = subprocess.run(
        ["timeout", "-k", "5", str(TIMEOUT), compiler, "-no_verif", "-no_ml",
         "-check_log", "log.smt2", *flags, fixture.name], cwd=work, capture_output=True)
    if proc.returncode in (124, 137):
        return "timeout", ("", ""), None
    out = ev.join_output(ev.decode_output(proc.stdout), ev.decode_output(proc.stderr))
    if proc.returncode == 2 and out.startswith(f'File "{fixture.name}", line'):
        return "rejects", ("", ""), None
    if proc.returncode != 0:
        raise ValueError(f"exit {proc.returncode} without a rejection: {out}")
    return ("accepts", count_queries((work / "log.smt2").read_text(encoding="utf-8")),
            (work / fixture.with_suffix(".gadti").name).read_bytes())


def compare(compilers, source, scratch, name, flags):
    """Return a program's row, or its failure, which must not cancel the other programs."""
    fixture = source / "examples" / f"{name}.gadt"
    try:
        (before, counts, old), (after, new_counts, new) = (
            run(compiler, fixture, scratch / side / name, flags.split())
            for side, compiler in compilers.items())
        if None not in (old, new) and old != new:
            raise ValueError("the two compilers infer different types")
    except (OSError, ValueError) as error:
        return ValueError(f"{name}: {error}")
    return dict(zip(COLUMNS, (name, before, *counts, after, *new_counts,
                              ev.normalize_flags(flags), ev.file_sha256(fixture))))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scratch", type=Path)
    parser.add_argument("--jobs", type=int, default=2, help="programs run at once (default 2)")
    args = parser.parse_args()
    meta = ev.parse_header_meta(ev.read_csv_with_header(RESULTS, strict=True)[0])
    refuse_mismatches("the count requires the versions of results.csv", [
        ("OCaml", meta["ocaml"], ev.first_line(["ocamlopt", "-version"])),
        ("Z3", ev.z3_version(meta["z3"]), ev.z3_version(ev.first_line(["z3", "--version"])))])
    scratch = Path(tempfile.mkdtemp(prefix="witness-", dir=args.scratch.resolve()))
    sources, compilers = {}, {}
    for side, revision in (("before", BEFORE), ("after", AFTER)):
        (scratch / side).mkdir()
        sources[side], compilers[side] = build(scratch / side, revision)
    inputs = [{path.relative_to(source): path.read_bytes()
               for path in (source / "bench/programs.tsv", *(source / "examples").glob("*.gadt"))}
              for source in sources.values()]
    if inputs[0] != inputs[1]:
        parser.exit(1, "No table: the two revisions have different programs\n")
    # The set of that time has no column of tags, which ev.load_programs expects.
    manifest = (sources["after"] / "bench/programs.tsv").read_text(encoding="utf-8")
    programs = [(name, flags) for name, _, flags, _ in
                (line.split("\t") for line in manifest.splitlines()
                 if line and not line.startswith("#"))]
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        rows = list(pool.map(
            lambda program: compare(compilers, sources["after"], scratch / "runs", *program),
            programs))
    failures = [row for row in rows if isinstance(row, Exception)]
    if failures:
        for failure in failures:
            print(failure, file=sys.stderr)
        parser.exit(1, f"No table: {len(failures)} of {len(rows)} programs failed\n")
    for line in (*ev.toolchain(compiler=compilers["after"], revision=AFTER,
                               profile=ev.MEASURED_PROFILE),
                 f"before: {BEFORE}",
                 f"before_compiler_sha256: {ev.file_sha256(compilers['before'])}",
                 f"programs: {len(rows)}",
                 f"limits: compiler {TIMEOUT} s, "
                 "checker 10000 ms and 1000000 resources (defaults of both revisions)"):
        print("# " + line)
    writer = csv.DictWriter(sys.stdout, COLUMNS, lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)


if __name__ == "__main__":
    main()

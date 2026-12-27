#!/usr/bin/env python3
"""Compare live checker runs on the trusted bench/programs.tsv fixtures.

Read only this compiler's -check_log protocol for ordinary checking. Each
command and reply occupies one line. One push encloses one query, including
all Z3 tactics tried on it. Compare the active declarations, definitions
and assertions literally, in order. Refuse divergent streams, interrupted
sessions and unrecognised commands. On divergence, classify only the
last query in the common command prefix. Every published count covers
the full stream. No Horn export, arbitrary SMT-LIB or user-supplied logs.
Read tagged checker failures and the ordinary benchmark
refusals below from the CLI. On success require exactly one unindented
-time summary in joined stdout and stderr, as in evaluate.py.

A refused log, a compiler timeout or a tool error fails its program alone.
Run the other programs, report every failure on stderr, and exit 1 without
a table. The finished rows then go to a file in the scratch parent named
INCOMPLETE-checker_solvers-*.csv. Any other error, such as a full disk,
aborts the run and keeps only the transcripts.

The scratch parent must be an existing directory. All writes start at
absent paths: the incomplete file itself, and the rest inside fresh private
directories. No existing file, link, FIFO, device, descriptor path or other
destination is supported. The completed CSV goes to stdout.

Programs named after the scratch directory restrict the run to those rows.
The header of such a table reads "programs: N of M", which gen_numbers.py
refuses, so a trial cannot be published by mistake. An incomplete file has
the same header.
"""

import sys

if sys.version_info < (3, 10):
    sys.exit("checker_solvers.py needs Python 3.10 or later for zip(strict=True). "
             f"{sys.executable} is Python {'.'.join(map(str, sys.version_info[:3]))}.")

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import csv
from itertools import zip_longest
from pathlib import Path
import re
import subprocess
import tempfile

import evaluate as ev

sys.path.insert(0, str(Path(ev.ROOT) / "tools"))
import diff_check_logs


SOLVERS = ("z3 -in", "cvc5 --incremental")
COLUMNS = ("sat", "unsat", "disagree", "z3_only", "cvc5_only", "neither")


def transcript(text):
    """Keep the command stream as well as the verdict of each portfolio."""
    lines = text.splitlines()
    answers = []
    checks = {}
    for session in diff_check_logs.parse_transcript(lines):
        if session.diagnostics:
            raise ValueError(f"solver diagnostic: {session.diagnostics}")
        for ob in session.obligations:
            if not ob.steps:
                raise ValueError("empty obligation")
            for i, step in enumerate(ob.steps):
                if (step.diagnostic or step.answer not in ("sat", "unsat", "unknown", "timeout")
                        or (i and ob.steps[i - 1].answer in ("sat", "unsat"))):
                    raise ValueError(f"unexpected solver step: {step}")
                checks[step.line] = i
            answers.append(ob.final_verdict())

    # Session and obligation numbers alone could align different formulas
    # after a solver-dependent retry. Keep even declarations outside pushes.
    commands = []
    for n, line in enumerate(lines, 1):
        if n in checks:
            if checks[n] == 0:
                commands.append("(check-sat)")
        elif not line or line.startswith("; -> ") or line == "(get-info :reason-unknown)":
            continue
        elif re.fullmatch(r"\(set-option :(?:timeout|rlimit|rlimit-per|tlimit-per) \d+\)", line):
            continue
        elif (line in ("(reset)", "(push 1)", "(pop 1)", '(echo "ready")',
                       "(set-logic ALL)", "(set-option :print-success false)")
              or line.startswith(("(declare-datatypes ", "(define-fun ", "(define-sort ",
                                  "(declare-const ", "(assert "))):
            commands.append(line)
        else:
            raise ValueError(f"unexpected checker log line {line!r}")
    return commands, answers


def outcome(z, c):
    zd, cd = z in ("sat", "unsat"), c in ("sat", "unsat")
    if zd and cd:
        return z if z == c else "disagree"
    if zd or cd:
        return "z3_only" if zd else "cvc5_only"
    return "neither"


def compare(z3, cvc5):
    matched = 0
    commands = zip_longest(z3[0], cvc5[0], fillvalue="<end of stream>")
    for n, (left, right) in enumerate(commands, 1):
        if left != right:
            last = "no matched query"
            if matched:
                z, c = z3[1][matched - 1], cvc5[1][matched - 1]
                last = f"last matched query {matched} ({outcome(z, c)})  z3={z}  cvc5={c}"
            raise ValueError(
                f"different SMT contexts or query sequences\n{last}\n"
                f"first differing command {n}\n  z3    {left}\n  cvc5  {right}")
        if left == "(check-sat)":
            matched += 1

    counts = Counter()
    exceptions = []
    for i, (z, c) in enumerate(zip(z3[1], cvc5[1], strict=True), 1):
        kind = outcome(z, c)
        counts[kind] += 1
        if kind not in ("sat", "unsat"):
            exceptions.append(f"{i}: {z} / {c}")
    return counts, " | ".join(exceptions)


def check(work, name, flags, source, solver, args):
    run = work / solver.split()[0]
    run.mkdir()
    filename = name + ".gadt"
    (run / filename).write_bytes(source)
    cmd = ev.checked_invargent_cmd(
        ev.EXE, [], flags.split(), filename, args,
        ["-check_solver", solver, "-check_log", "queries", "-time"])
    proc = subprocess.run(["timeout", "-k", "5", "600", *cmd], cwd=run,
                          capture_output=True, text=True)
    out = ev.join_output(proc.stdout, proc.stderr)
    log = run / "queries"
    if proc.returncode in (124, 137):
        raise RuntimeError(f"{name}/{solver} did not finish in 600 s")
    expected = None
    if proc.returncode == 0:
        try:
            expected = int(ev.checker_timing(out)["queries"])
        except ev.ToolError as exc:
            raise RuntimeError(f"{name}/{solver}: {exc}") from exc
        if not (run / (name + ".gadti")).is_file():
            raise RuntimeError(f"{name}/{solver}: missing signature")
        verdict = "accepted"
    elif proc.returncode == 2 and (m := ev.CHECKER_REJECTION.search(out)):
        verdict = m[1]
    elif (proc.returncode == 2 and ev.checker_failure(out)[0] is None
          and (ev.classify_rejection(out) in ("parse_error", "value_restriction")
               or re.search(r"^(No answer|Contradiction) in ", out, re.M))):
        # Even a failed search can have checked earlier definitions.
        verdict = "rejected"
    else:
        raise RuntimeError(f"{name}/{solver}: exit {proc.returncode}: {out}")
    if verdict == "rejected" and not log.exists():
        return verdict, ([], [])
    stream = transcript(log.read_text())
    if expected is not None and len(stream[1]) != expected:
        raise ValueError(f"{name}/{solver}: transcript and checker query counts differ")
    return verdict, stream


def benchmark(row, args):
    name, _, flags, _, _ = row
    source, digest = ev.read_fixture(name)
    work = Path(tempfile.mkdtemp(dir=args.scratch, prefix=name + "-"))
    try:
        runs = [check(work, name, flags, source, s, args) for s in SOLVERS]
        counts, exceptions = compare(*(stream for _, stream in runs))
    except ValueError as exc:
        raise ValueError(f"{name}: {exc}") from exc
    return [name, *(v for v, _ in runs), *(counts[k] for k in COLUMNS),
            exceptions, flags, digest]


def attempt(row, args):
    """Return a program's failure, so that it does not cancel the other programs."""
    try:
        return benchmark(row, args)
    except (ValueError, RuntimeError) as exc:
        return exc


def write_table(out, toolchain, limits, results, total):
    count = f"programs: {len(results)}" + (f" of {total}" if len(results) < total else "")
    for line in (*toolchain, count, *limits):
        print("# " + line, file=out)
    writer = csv.writer(out, lineterminator="\n")
    writer.writerow(["program", "z3", "cvc5", *COLUMNS, "exceptions", "flags", "fixture_sha256"])
    writer.writerows(results)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scratch", type=Path)
    parser.add_argument("programs", nargs="*",
                        help="programs to run (default: all of bench/programs.tsv)")
    args = parser.parse_args()
    manifest = ev.one_search(ev.load_programs())
    try:
        rows = ev.select_programs(manifest, args.programs)
    except ValueError as exc:
        parser.error(str(exc))
    names = [r[0] for r in rows]
    if not names or len(set(names)) != len(names) or not all(re.fullmatch(r"\w+", n) for n in names):
        parser.error("expected distinct fixture names")
    ev.prepare_compiler()
    toolchain = ev.toolchain()
    limits = [
        "cvc5: " + ev.first_line(["cvc5", "--version"]),
        "limits: 600 s per compiler run, " + ev.format_checker_limit(ev.effective_check_timeout(args))]
    results, failed = [], []
    with ThreadPoolExecutor(max_workers=2) as pool:
        for name, result in zip(names, pool.map(lambda row: attempt(row, args), rows)):
            if isinstance(result, Exception):
                failed.append(name)
                print(result, file=sys.stderr, flush=True)
            else:
                results.append(result)
    if failed:
        with tempfile.NamedTemporaryFile(
                "w", dir=args.scratch, prefix="INCOMPLETE-checker_solvers-", suffix=".csv",
                encoding="utf-8", newline="", delete=False) as out:
            write_table(out, toolchain, limits, results, len(manifest))
        parser.exit(1, f"No table: {len(failed)} of {len(rows)} programs failed: {', '.join(failed)}\n"
                       f"Finished rows: {out.name}\n")
    write_table(sys.stdout, toolchain, limits, results, len(manifest))


if __name__ == "__main__":
    main()

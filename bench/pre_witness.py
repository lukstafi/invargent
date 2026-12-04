#!/usr/bin/env python3
"""Recover the verdicts for the 221 programs in the pre-witness results.

The pinned CSV supplies outcomes and the first 160 characters of a checker
rejection's first line. Only the explicit unknown and refutation forms below
give an archived rejection a verdict. Replay uses the old exception's Boolean,
and requires the same rejection headline. Issue summaries, Horn solver
verdicts, fixture names and later compiler runs supply no baseline verdicts.

Run with --out pointing to a scratch directory. The replay builds the archived
compiler there and uses its original checker limits. Z3 5.4.1 and the archived
OCaml version must be on PATH. The CSV contains verdicts and input provenance.
"""

import argparse
import csv
import hashlib
import io
from pathlib import Path
import re
import subprocess
import tempfile

from evaluate import ROOT, first_line, normalize_flags, run, toolchain


ARCHIVE = "3b05d8c2f8d054110a8f3f285979f6ce838dffd0"
REVISION = "facc6d2649e24112ffb258ae5707e7241e9bf6c5"
INFER_TIMEOUT = 180
UNKNOWN_HEADLINES = (
    "Checker: the solver could not decide whether these conclusions hold "
    "[the solver ran out of its limit; see -check_rlimit]:",
    "Checker: the solver could not decide whether these conclusions hold "
    "[the solver answered unknown: ",
)
REFUTED_HEADLINES = (
    "Checker: these conclusions cannot hold together with the others sharing "
    "their choice of types:",
    "Checker: the branch ending in assert false is reachable: its premises do "
    "not contradict each other under the inferred types, in the arm at line ",
)
VERDICT_TAG = re.compile(r"Checker verdict: (refuted|undecided)")


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def archived_verdict(outcome, detail):
    """Return None when a recorded checker rejection needs a replay."""
    if outcome == "accepts":
        return "accepted", ""
    if outcome == "rejects":
        return "", "compiler failure without a checker verdict"
    if outcome == "timeout":
        return "", "compiler timed out without a recorded checker verdict"
    if outcome != "checker rejects":
        raise ValueError(f"unknown archived outcome {outcome!r}")
    if detail == UNKNOWN_HEADLINES[0] or detail.startswith(UNKNOWN_HEADLINES[1]):
        return "undecided", ""
    if detail == REFUTED_HEADLINES[0] or detail.startswith(REFUTED_HEADLINES[1]):
        return "refuted", ""
    return None


def build_replay(scratch):
    source = scratch / "source"
    source.mkdir()
    archive = scratch / "source.tar"
    git("archive", f"--output={archive}", REVISION)
    subprocess.run(["tar", "-xf", archive, "-C", source], check=True)
    driver = source / "src" / "InvarGenT.ml"
    original = b"  | Checker.Rejected {msg; loc; _} ->\n"
    instrumented = (
        b"  | Checker.Rejected {msg; loc; refuted} ->\n"
        b'    Format.eprintf "Checker verdict: %s@\\n%!"\n'
        b'      (if refuted then "refuted" else "undecided");\n'
    )
    text = driver.read_bytes()
    if text.count(original) != 1:
        raise ValueError("the pinned source lacks the expected rejection handler")
    driver.write_bytes(text.replace(original, instrumented))
    build_dir = source / "_build"
    subprocess.run(
        ["dune", "build", "--root", source, "--build-dir", build_dir, "src/Main.exe"],
        cwd=source, check=True,
    )
    return build_dir / "default" / "src" / "Main.exe"


def replay(compiler, scratch, name, flags, fixture, headline):
    work = scratch / name
    work.mkdir()
    filename = name + ".gadt"
    (work / filename).write_bytes(fixture)
    status, output, _ = run(
        [compiler, "-no_verif", "-no_ml", "-horn", name + ".smt2",
         *flags.split(), filename],
        INFER_TIMEOUT, cwd=work,
    )
    (work / "compiler.log").write_text(output, encoding="utf-8")
    if status is None:
        return "", "replay timed out"
    lines = output.splitlines()
    diagnostic = next((line[:160] for line in lines if line.startswith("Checker:")), "")
    if status != 2 or diagnostic != headline:
        return "", "replay did not reproduce the archived rejection headline"
    tags = [match.group(1) for line in lines if (match := VERDICT_TAG.fullmatch(line))]
    if len(tags) != 1:
        raise ValueError(f"{name}: expected one instrumented checker verdict")
    return tags[0], ""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True, help="scratch directory")
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    scratch = Path(tempfile.mkdtemp(prefix="pre-witness-", dir=out))
    print(f"Replay work and diagnostics in {scratch}", flush=True)

    recorded = git("show", f"{ARCHIVE}:bench/results/results.csv")
    archive_toolchain = git("show", f"{ARCHIVE}:bench/results/toolchain.txt")
    archived = dict(line.split(": ", 1) for line in archive_toolchain.decode().splitlines())
    if archived["invargent"] != REVISION:
        raise ValueError("archive and replay compiler revisions differ")
    ocaml_version = first_line(["ocamlopt", "-version"])
    if (ocaml_version != archived["ocaml"]
            or first_line(["z3", "--version"]) != archived["spacer"]):
        raise ValueError("replay requires the archived OCaml and Z3 versions")
    compiler = build_replay(scratch)
    header = toolchain(compiler=compiler, revision=REVISION, ocaml_version=ocaml_version) + [
        f"limits: compiler {INFER_TIMEOUT} s, "
        "checker 10000 ms and 1000000 resources (archived defaults)",
        "archive: " + ARCHIVE + ":bench/results/results.csv",
        "archive_sha256: " + hashlib.sha256(recorded).hexdigest(),
        "archive_date: " + archived["date"],
        "archive_machine: " + archived["machine"],
        "compiler_instrumentation: print Checker.Rejected.refuted at the CLI catch",
    ]

    results = []
    for row in csv.DictReader(io.StringIO(recorded.decode(), newline="")):
        name = row["program"]
        fixture = git("show", f"{REVISION}:examples/{name}.gadt")
        flags = normalize_flags(row["flags"])
        if "-no_check" in flags.split():
            raise ValueError(f"{name}: archived row disables the checker")
        outcome, detail = row["invargent"], row["detail"]
        decision = archived_verdict(outcome, detail)
        if decision is None:
            verdict, reason = replay(compiler, scratch, name, flags, fixture, detail)
            source = "replay"
            print(f"{name}: {verdict or reason}", flush=True)
        else:
            verdict, reason = decision
            source = "archive"
        results.append(dict(program=name, tier=row["tier"], invargent=outcome,
                            checker_verdict=verdict, verdict_source=source,
                            reason=reason, detail=detail, flags=flags,
                            fixture_sha256=hashlib.sha256(fixture).hexdigest()))

    destination = out / "pre_witness.csv"
    with destination.open("w", encoding="utf-8", newline="") as output:
        for line in header:
            output.write(f"# {line}\n")
        writer = csv.DictWriter(output, fieldnames=list(results[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(results)
    print(f"Wrote {len(results)} rows to {destination}", flush=True)


if __name__ == "__main__":
    main()

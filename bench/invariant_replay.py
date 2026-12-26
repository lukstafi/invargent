#!/usr/bin/env python3
"""Replay the accepted rows of the trusted results.csv at its compiler revision.

Only the pinned Checker's -check_verbose line beginning "Checker: " followed
by the item name and ", with invariants:" records a retry. Derivation messages,
formulas and diagnostics supply no evidence of use. This recognizer is specific
to the pinned printer and fixtures. Check the printer before changing REVISION
or using replay_results on a new measurement. A row measured with -auto is
replayed under the settings that won, so the count comes from one search.

The CSV goes to stdout after the whole replay succeeds. The scratch parent
must be an existing directory. All files go under a fresh private subdirectory
at absent paths (including archive extraction, build and compiler outputs).
No existing destination, link, special file or descriptor path is supported.
"""

import argparse
import csv
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import evaluate as ev
from pre_witness import git, refuse_mismatches


REVISION = "3f70a1c6c5550113b561bb15df7126f96a259957"


def replay(compiler, source, scratch, row, args):
    name = row["program"]
    flags = ev.winning_flags(row)
    if (not re.fullmatch(r"[a-zA-Z0-9_]+", name) or "-no_check" in flags
            or row["checker_verdict"] != "accepted"):
        raise ValueError(f"expected a checked program for {name!r}")
    work = scratch / name
    work.mkdir()
    gadt = name + ".gadt"
    (work / gadt).write_bytes((source / "examples" / gadt).read_bytes())
    if ev.file_sha256(work / gadt) != row["fixture_sha256"]:
        raise ValueError(f"{name}: fixture differs from results.csv")
    cmd = ev.checked_invargent_cmd(
        compiler, ["-horn", name + ".smt2"], flags, gadt, args, ["-check_verbose"])
    proc = subprocess.run(["timeout", "-k", "5", "600", *cmd], cwd=work,
                          stdout=subprocess.PIPE, check=True)
    signature = ev.normalize((work / (name + ".gadti")).read_text(encoding="utf-8"))
    if ev.signature_sha256(signature) != row["signature_sha256"]:
        raise ValueError(f"{name}: signature differs from results.csv")
    retries = re.findall(rb"^Checker: .+, with invariants:", proc.stdout, re.MULTILINE)
    return name, len(retries)


def replay_results(parent, results, revision):
    args = argparse.Namespace(check_timeout=ev.DEFAULT_CHECK_TIMEOUT_MS)
    digest = ev.file_sha256(results)
    header, _, rows = ev.read_csv_with_header(results, strict=True)
    meta = ev.parse_header_meta(header)
    limit = ev.format_checker_limit(ev.effective_check_timeout(args))
    refuse_mismatches("replay requires the recorded versions and checker limit", [
        ("compiler", meta["invargent"], revision),
        ("OCaml", meta["ocaml"], ev.first_line(["ocamlopt", "-version"])),
        ("Z3", ev.z3_version(meta["z3"]), ev.z3_version(ev.first_line(["z3", "--version"]))),
        # The header lists the checker limit among others.
        ("checker limit", limit if limit in meta["limits"] else meta["limits"], limit)])
    scratch = Path(tempfile.mkdtemp(prefix="invariants-", dir=parent.resolve()))
    print(f"Replay in {scratch}", file=sys.stderr)
    source = scratch / "source"
    source.mkdir()
    archive = scratch / "source.tar"
    git("archive", f"--output={archive}", revision)
    subprocess.run(["tar", "-xf", archive, "-C", source], check=True)
    build_dir = source / "_build"
    subprocess.run(["dune", "build", "--profile", ev.MEASURED_PROFILE,
                    "--root", source, "--build-dir", build_dir, "src/Main.exe"],
                   cwd=source, stdout=sys.stderr, check=True)
    compiler = build_dir / "default/src/Main.exe"
    counts = [replay(compiler, source, scratch, row, args)
              for row in rows if row["invargent"] == "accepts"]
    if digest != ev.file_sha256(results):
        raise ValueError("results.csv changed during replay")
    for line in ev.toolchain(compiler=compiler, revision=revision,
                             profile=ev.MEASURED_PROFILE):
        print("# " + line)
    print("# results_sha256: " + digest)
    print("# " + limit)
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["program", "invariant_retries"])
    writer.writerows(counts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scratch", type=Path)
    args = parser.parse_args()
    replay_results(args.scratch, Path(ev.ROOT) / "bench/results/results.csv", REVISION)


if __name__ == "__main__":
    main()

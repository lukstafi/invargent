#!/usr/bin/env python3
"""Run one half of the paper evaluation or compare two completed halves.

Trust the checkout, its Git history and the private scratch parent. Read the
tools' CSVs, toolchain keys, version lines and our own run.json. Compare Git
blobs as bytes for publication. Do not parse logs, prose or rendered tables.
Only an absent output directory outside the checkout is supported. mkdir
refuses existing files, directories, links, FIFOs, devices, descriptor paths
and all other existing nodes. Use a stable parent without descriptor aliases
or concurrent writers. Inside the new directory the evaluator alone rewrites
its own regular ablation files for the serial recheck. Dune manages _build.
The opt-in search-fault study creates four absent CSVs in a new subdirectory,
with a copy of the fault catalogue it used.
The paper's generator must accept them, or the half fails. The opt-in
mutation study creates three absent CSVs in another new subdirectory.
mutation_study.py --report must accept them, and on a full run the paper's
generator too, or the half fails.

A failed half has no usable receipt. Start again in a fresh directory.
Compare only intact copies from successful runs. Only exit zero gives a
summary. The caller schedules quiet hosts, transfers the files and publishes.
"""

import argparse
from contextlib import redirect_stdout
import json
import os
from pathlib import Path
import re
import shutil
import statistics
import subprocess
import sys
import tempfile

import compare
import evaluate as ev
import invariant_replay
import mutation_study
from pre_witness import git
import search_faults


ROOT = Path(ev.ROOT)
sys.path.insert(0, str(ROOT / "doc/icfp27"))
import gen_numbers  # noqa: E402

TABLES = ("results", "entry_any", "floor_division", "ablation")
PUBLICATION = ("toolchain.txt", "invariant_retries.csv", "round_trip.csv",
               *(table + ext for table in TABLES for ext in (".csv", ".md")))
REPEATS = ("binary_plus_harder", "interior_result_key", "switched_result_band")
# The -auto row wins with settings of its own, so a subset reaches the check of
# the winners, the auto_* columns and the replay under the winning settings.
SAMPLE = ("liquid_bsearch", "non_pointwise_leq")
# floor_division.py refuses a program outside the dsolve tier.
FLOOR_SAMPLE = ("liquid_bsearch",)
# The recheck needs an `other type` ablation cell, which SAMPLE lacks.
FAULT_SAMPLE = ("liquid_bsearch2_simpler",)
FAULT_FILES = tuple(f"search_faults/{name}" for name in
                    ("baseline.csv", "ablation_other_type.csv", "results.csv", "annotated.csv",
                     "manifest.tsv"))
MUTATION_FILES = tuple(f"mutation/{name}.csv" for name in ("plan", "results", "annotated"))
SOLVERS = "spacer,spacer_int,eldarica,golem"


def commit(ref):
    return git("rev-parse", "--verify", "--end-of-options", ref + "^{commit}").decode().strip()


def check_checkout(revision):
    if git("status", "--porcelain") or commit("HEAD") != revision:
        raise ValueError(f"expected a clean checkout at {revision}")


def check_versions():
    if not shutil.which("timeout"):
        raise ValueError("need timeout on PATH for the invariant replay")
    versions = ev.parse_header_meta(ev.toolchain(SOLVERS.split(",")),
                                    {"ocaml", "z3", "eldarica", "golem"})
    if (versions["ocaml"] != "5.5.1" or versions["eldarica"] != "Eldarica v2.3"
            or versions["golem"] != "Golem 0.9.0"
            or ev.z3_version(versions["z3"]) != "Z3 version 5.4.1 - 64 bit"):
        raise ValueError(f"expected the paper toolchain, found {versions}")


def repeats(subset):
    rounds = 1 if subset else 3
    for i in range(1, rounds + 1):
        for name in SAMPLE if subset else REPEATS:
            yield name, f"{i}-{name}/export_only.csv"


def files_for_comparison(subset):
    return (*PUBLICATION, *(path for _, path in repeats(subset)))


def recorded_studies(directory, receipt):
    """The files of the optional studies this half made.

    A half without a study has neither its directory nor its digests. Skipping
    a study with files but no digests, as in a run from before the receipt
    covered them, would pass those files unchecked.
    """
    recorded = []
    for study, files in (("search_faults", FAULT_FILES), ("mutation", MUTATION_FILES)):
        missing = [path for path in files if path not in receipt["sha256"]]
        if not missing:
            recorded.extend(files)
        elif len(missing) < len(files) or os.path.lexists(directory / study):
            raise ValueError(f"{directory}: run.json has no digest for {', '.join(missing)}")
    return recorded


def run_study(out, subset):
    directory = out / "mutation"
    directory.mkdir()
    plan = directory / "plan.csv"
    results = out / "results.csv"
    plan_text = mutation_study.make_plan(results)
    plan.write_text(plan_text, encoding="utf-8")
    for retry, filename in ((False, "results.csv"), (True, "annotated.csv")):
        with (directory / filename).open("x", encoding="utf-8", newline="") as stream:
            with redirect_stdout(stream):
                mutation_study.run_study(plan_text, retry, plan)
    mutation_study.report(results, directory)
    # The paper needs the match failures of only_guarded_arm, which SAMPLE lacks.
    if not subset:
        gen_numbers.mutation_counts(directory)


def refuse_tool_errors(path):
    _, _, rows = ev.read_csv_with_header(path, strict=True)
    failed = [row["program"] for row in rows if "tool_error" in
              (row["off_verdict"], row["on_verdict"], row.get("cli_verdict"))]
    if failed:
        raise ValueError(f"{path}: the intact compiler failed on {', '.join(failed)}")


def run_fault_study(out, revision, ablation, selection):
    baseline, recheck, results, annotated, manifest = (out / path for path in FAULT_FILES)
    # The CSVs name this catalogue by digest, and the one in bench/search_faults
    # moves on with the search.
    shutil.copyfile(search_faults.MANIFEST, manifest)
    # A seeded fault may crash its compiler. The intact one may not, and
    # stopping here saves the twelve builds and their runs.
    search_faults.write_output(search_faults.run_baseline(
        jobs=4, revision=revision, selection=selection), baseline)
    refuse_tool_errors(baseline)
    search_faults.write_output(search_faults.run_ablation_other_type(
        ablation_path=ablation, revision=revision), recheck)
    refuse_tool_errors(recheck)
    search_faults.write_output(search_faults.run_fault_batch(
        ["all"], baseline, jobs=4, revision=revision, selection=selection), results)
    search_faults.write_output(search_faults.retry_exports(
        results, baseline, revision=revision), annotated)
    gen_numbers.search_fault_counts(baseline.parent, ablation)


def create_output(out):
    # The checkout can have several spellings on a case-insensitive volume.
    parent = out.parent.resolve(strict=True)
    if any(path.samefile(ROOT) for path in (parent, *parent.parents)):
        raise ValueError("choose a scratch directory outside the checkout")
    out.mkdir(mode=0o700)


def run(out, subset, mutation, faults):
    revision = commit("HEAD")
    check_checkout(revision)
    check_versions()
    if faults:
        search_faults.check_patches(revision)
    create_output(out)
    ev.prepare_compiler()
    # The studies' own binaries stay on the dev build, whose check of the row
    # order can catch an edit or a fault. The steps below time only the release one.
    targets = ["src/GuardProbe.exe"] if mutation else []
    if faults:
        targets += ["src/FaultProbe.exe", "src/Main.exe"]
    if targets:
        ev.dune_build(*targets, check=True)

    def evaluate(*args, script="evaluate.py", dest=out, jobs=4):
        # Each step repeats the build above, which Dune finds up to date, because
        # read_tables refuses the revision that --no-build records.
        cmd = [sys.executable, "-B", ROOT / "bench" / script,
               "--out", dest, "--jobs", str(jobs), *args]
        print(*cmd, file=sys.stderr, flush=True)
        subprocess.run(cmd, cwd=ROOT, check=True)

    selected = SAMPLE if subset else ()
    limits = ("--infer-timeout", "180", "--check-timeout", "60000")
    checked = (*limits, "--answer-timeout", "900", "--chc-timeout", "60", "--solvers", SOLVERS)
    evaluate(*checked, *selected)
    ev.check_auto_winners(out / "results.csv")
    evaluate("--ablation", "--infer-timeout", "180", *selected)
    evaluate("--recheck", jobs=1)
    if mutation:
        # A refusal fails the half, so both studies precede the remaining
        # tables. This one reads only results.csv.
        run_study(out, subset)
    if faults:
        # This study rechecks cells of the final ablation.csv.
        ablation = out / "ablation.csv"
        (out / "search_faults").mkdir()
        if subset:
            sample = out / "search_faults/sample"
            evaluate("--ablation", "--infer-timeout", "180", *FAULT_SAMPLE, dest=sample)
            ablation = sample / "ablation.csv"
        run_fault_study(out, revision, ablation, FAULT_SAMPLE if subset else ())
    evaluate("--entry", "any", *checked, *selected)
    # liquid_fft.existential.hoisted is refused only after minutes. At 180 s one
    # host could time out where the other refuses, and the comparison would fail.
    evaluate("--infer-timeout", "600", "--check-timeout", "60000",
             *(FLOOR_SAMPLE if subset else ()), script="floor_division.py")
    evaluate("--round-trip", *limits, *selected)
    for name, path in repeats(subset):
        print(f"{path} load {os.getloadavg()}", file=sys.stderr)
        evaluate("--export-only", *limits, name, dest=(out / path).parent, jobs=1)

    with (out / "invariant_retries.csv").open("x", encoding="utf-8", newline="") as stream:
        with redirect_stdout(stream):
            invariant_replay.replay_results(out, out / "results.csv", revision)
    check_checkout(revision)
    files = (*files_for_comparison(subset), *(FAULT_FILES if faults else ()),
             *(MUTATION_FILES if mutation else ()))
    receipt = dict(measured_revision=revision, platform=sys.platform, subset=subset,
                   sha256={path: ev.file_sha256(out / path) for path in files})
    read_tables(out, receipt)
    (out / "run.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")


def read_retries(directory, revision, results):
    label = "invariant_retries.csv"
    header, fields, rows = ev.read_csv_with_header(directory / label, strict=True)
    replay = ev.parse_header_meta(header, {"invargent", "profile", "results_sha256"})
    if (replay.get("invargent") != revision
            or replay.get("results_sha256") != ev.file_sha256(directory / "results.csv")):
        raise ValueError("invariant replay does not match results.csv")
    require_measured_profile(label, replay)
    if fields != ["program", "invariant_retries"]:
        raise ValueError(f"{label}: expected program,invariant_retries")
    accepted = {r["program"] for r in results if r["invargent"] == "accepts"}
    retries = {}
    for row in rows:
        name = row["program"]
        count = row["invariant_retries"]
        if None in row or not re.fullmatch("[0-9]+", count or ""):
            raise ValueError(f"{label}: invalid retry count for {name}")
        retries[name] = int(count)
    if len(retries) != len(rows) or retries.keys() != accepted:
        raise ValueError(f"{label}: expected one row per accepted program")
    return retries


def read_round_trip(directory, revision, compiler, results):
    """Read round_trip.csv, which has a row for each row of results.csv."""
    table = compare.read_run(directory / "round_trip.csv")
    if (table[2].get("invargent") != revision
            or table[2].get("compiler_sha256") != compiler):
        raise ValueError(f"round_trip.csv: expected rows measured at {revision}")
    require_measured_profile("round_trip.csv", table[2])
    if table[1].keys() != results.keys():
        raise ValueError("round_trip.csv: expected the programs of results.csv")
    # A run near the time limit can end either way, so this does not fail the half.
    for (name, _), row in sorted(table[1].items()):
        if (row["invargent"] == "accepts") != (results[name, ""]["invargent"] == "accepts"):
            print(f"{directory}: {name} is accepted in only one of results.csv "
                  "and round_trip.csv", file=sys.stderr)
    return table


def require_measured_profile(path, meta):
    """Refuse a table without a profile too: it may come from a dev build."""
    if meta.get("profile") != ev.MEASURED_PROFILE:
        raise ValueError(f"{path}: expected a {ev.MEASURED_PROFILE} build, "
                         f"found profile {meta.get('profile')!r}")


def read_tables(directory, receipt):
    revision = receipt["measured_revision"]
    toolchain = ev.parse_header_meta((directory / "toolchain.txt").read_text(
        encoding="utf-8").splitlines())
    tables = {}
    for name in TABLES:
        table = compare.read_run(directory / (name + ".csv"))
        if table[2].get("invargent") != toolchain.get("invargent"):
            raise ValueError(f"{name}.csv: revision differs from toolchain.txt")
        if (not table[1] or table[2].get("invargent") != revision
                or table[2].get("compiler_sha256") != toolchain["compiler_sha256"]):
            raise ValueError(f"{name}.csv: expected rows measured at {revision}")
        require_measured_profile(name + ".csv", table[2])
        tables[name] = table
    retries = read_retries(directory, revision, tables["results"][1].values())
    round_trip = read_round_trip(directory, revision, toolchain["compiler_sha256"],
                                 tables["results"][1])
    times = {}
    for name, path in repeats(receipt["subset"]):
        _, rows, meta = compare.read_run(directory / path)
        if (meta.get("invargent") != revision or set(rows) != {(name, "")}
                or rows[name, ""]["invargent"] != "accepts"):
            raise ValueError(f"{path}: expected one acceptance at {revision}")
        require_measured_profile(path, meta)
        times.setdefault(name, []).append(float(rows[name, ""]["infer_time"]))
    return tables, times, retries, round_trip


def load_run(directory, platform):
    receipt = json.loads((directory / "run.json").read_text(encoding="utf-8"))
    if receipt["platform"] != platform:
        raise ValueError(f"{directory}: expected {platform}")
    for path in (*files_for_comparison(receipt["subset"]), *recorded_studies(directory, receipt)):
        if ev.file_sha256(directory / path) != receipt["sha256"][path]:
            raise ValueError(f"{directory / path}: changed since run")
    return receipt, *read_tables(directory, receipt)


def timing(left, right, column, verdict):
    ratios = []
    for key, row in left.items():
        if row[verdict] in ("timeout", "killed"):
            continue
        seconds = float(row[column])
        if seconds >= 1:
            ratios.append(float(right[key][column]) / seconds)
    if not ratios:
        return dict(count=0, median=None, min=None, max=None)
    return dict(count=len(ratios), median=statistics.median(ratios),
                min=min(ratios), max=max(ratios))


def baseline_tables(publication):
    toolchain = git("show", f"{publication}:bench/results/toolchain.txt")
    revision = ev.parse_header_meta(toolchain.decode().splitlines())["invargent"]
    with tempfile.TemporaryDirectory() as scratch:
        for table in TABLES:
            path = Path(scratch) / (table + ".csv")
            path.write_bytes(git("show", f"{publication}:bench/results/{path.name}"))
            run = compare.read_run(path)
            if run[2].get("invargent") != revision:
                raise ValueError(f"{path.name}: revision differs from baseline toolchain.txt")
            yield table, run


def summarize(mac, linux, baseline=None, published=None):
    first, left, mac_times, mac_retries, mac_trip = load_run(mac, "darwin")
    second, right, linux_times, linux_retries, linux_trip = load_run(linux, "linux")
    revision = first["measured_revision"]
    if revision != second["measured_revision"] or first["subset"] != second["subset"]:
        raise ValueError("both hosts must measure the same revision and selection")
    summary = dict(measured_revision=revision, publication_revision=None,
                   subset=first["subset"],
                   table_sha256={name + ".csv": first["sha256"][name + ".csv"] for name in TABLES},
                   repeats_seconds=dict(mac=mac_times, linux=linux_times))
    if published:
        publication = commit(published)
        for path in (*PUBLICATION, *recorded_studies(mac, first)):
            if git("show", f"{publication}:bench/results/{path}") != (mac / path).read_bytes():
                raise ValueError(f"{path} differs from publication {publication}")
        summary["publication_revision"] = publication

    with redirect_stdout(sys.stderr):
        if baseline:
            publication = commit(baseline)
            summary["baseline_publication_revision"] = publication
            for name, old in baseline_tables(publication):
                if name == "results":
                    summary["baseline_measured_revision"] = old[2]["invargent"]
                print(f"{name}: baseline publication {publication} vs Mac")
                compare.show_changes(old, left[name], ablation=name == "ablation")
        changed = []
        for name in TABLES:
            print(f"{name}: Mac vs Linux")
            if compare.show_changes(left[name], right[name], ablation=name == "ablation"):
                changed.append(name)
        if mac_retries != linux_retries:
            changed.append("invariant_retries")
            for name in sorted(mac_retries.keys() | linux_retries.keys()):
                a, b = mac_retries.get(name, "missing"), linux_retries.get(name, "missing")
                if a != b:
                    print(f"invariant_retries.csv: {name}: Mac {a}, Linux {b}")
        # Its rows stay out of the paired counts, which the paper gives for four tables.
        print("round_trip: Mac vs Linux")
        if compare.show_changes(mac_trip, linux_trip):
            changed.append("round_trip")
        if changed:
            raise ValueError("cross-host differences in " + ", ".join(changed))

    counts = {name: len(left[name][1]) for name in TABLES}
    summary["paired_by_table"] = counts
    summary["paired_rows"] = sum(counts.values())
    summary["linux_over_mac"] = {
        name: timing(left[name][1], right[name][1], column, verdict)
        for name, column, verdict in (("results", "infer_time", "invargent"),
                                      ("floor_division", "time", "outcome"))}
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    host = commands.add_parser("run", help="measure a clean HEAD on this host")
    host.add_argument("out", type=Path)
    host.add_argument("--subset", action="store_true", help="exercise each step on a small sample")
    host.add_argument("--mutation", action="store_true", help="also run the mutation study")
    host.add_argument("--search-faults", action="store_true",
                      help="also run the search-fault study")
    pair = commands.add_parser("compare", help="check two runs and print JSON")
    pair.add_argument("mac", type=Path)
    pair.add_argument("linux", type=Path)
    pair.add_argument("--baseline", help="previous publication commit for a descriptive diff")
    pair.add_argument("--published", help="verify and record the commit publishing the Mac files")
    args = parser.parse_args()
    try:
        if args.command == "run":
            run(args.out.absolute(), args.subset, args.mutation, args.search_faults)
        else:
            print(json.dumps(summarize(args.mac, args.linux, args.baseline, args.published),
                             indent=2, allow_nan=False))
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()

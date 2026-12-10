#!/usr/bin/env python3
"""Tally old-search versus -new_search parity over the fixture corpus.

Reads the live fixture list, per-fixture compiler flags, `expected_rejections`,
and `must_decide` from `src/InvarGenTTest.ml` and `bench/programs.tsv` through
`src/CheckProgramFlags.exe --list`, failing closed on any flag mismatch, unknown
tag, or malformed suite definition.

For each selected fixture, runs `invargent -no_verif -no_ml` twice in fresh
temporary directories — once with the default search and once with `-new_search`
— under the same flags, per-run wall-clock timeout (`--infer-timeout`), and
checker timeout (`--check-timeout`; `must_decide` fixtures always use
`-check_timeout 0`, matching `InvarGenTTest.ml`).

Reads only the process exit status, stdout/stderr (`Checker: [refuted]`,
`Checker: [undecided]`, legacy `Checker:` verdict headlines, and
`evaluate.classify_rejection`), the generated `<program>.gadti`, and
`examples/<program>.gadti.target` when present. On a nonzero exit it uses
`evaluate.checker_failure` to distinguish verdicts from tool errors such as
missing solvers or broken solver protocols. Compares each accepted signature
with its target using `evaluate.signature_tokens`, as in `results.csv`'s
`expected_type`. Compares the two searches and hashes their signatures after
collapsing whitespace.
Deliberately does not compile or run exported OCaml, run CHC
solvers, execute inline unit tests in `InvarGenTTest.ml`, judge which side of a
disagreement is preferable (#350), or write any file inside the checkout unless
`--out` points there.

An optional suite log contributes only lines of the form
`INVARGENT_PASS_COUNT<TAB>old|new<TAB>fixture<TAB>nonnegative integer`.
The fixture key is an example basename or a `bench/floor/` key without
the `.gadt` suffix. A malformed record is an input error. Other suite log
lines, including OUnit verdicts and the human search trace, are ignored.

Exits non-zero on tool or input errors (build failure, missing binary/fixture,
malformed listing, compiler launch failure, CLI option errors such as an
unsupported `-new_search`, checker solver infrastructure failures, or exit 0
without `.gadti`). A completed tally exits 0 even when the two searches
disagree.
"""
import argparse
import collections
import concurrent.futures
import csv
import hashlib
import os
import re
import subprocess
import sys
import tempfile
from types import SimpleNamespace

sys.dont_write_bytecode = True

BENCH_DIR = os.path.dirname(os.path.abspath(__file__))
if BENCH_DIR not in sys.path:
    sys.path.insert(0, BENCH_DIR)

import evaluate as ev  # noqa: E402

CHECK_FLAGS_EXE = os.path.join(ev.ROOT, "_build", "default", "src", "CheckProgramFlags.exe")
SUITE_SOURCE = os.path.join(ev.ROOT, "src", "InvarGenTTest.ml")
MANIFEST_PATH = os.path.join(ev.ROOT, "bench", "programs.tsv")

LISTING_HEADER = [
    "program", "in_suite", "in_manifest", "flags", "expected_rejection", "must_decide",
]
VALID_IN_SUITE = frozenset({"active", "todo", "none"})
VALID_BOOL_CELL = frozenset({"0", "1"})
CLI_OPTION_ERROR = re.compile(
    r"^.+: (?:unknown option '[^']+'|option '[^']+' needs an argument|"
    r"wrong argument '[^']+'; option '[^']+' expects .+)\.$"
)
SUITE_PASS_RECORD = re.compile(
    r"INVARGENT_PASS_COUNT\t(old|new)\t((?:bench/floor/)?[A-Za-z0-9_.-]+)\t([0-9]+)"
)

BOTH_SAME_CLASS = {
    "rejects": "both_reject",
    "timeout": "both_timeout",
    "checker_refuted": "both_checker_refuted",
    "checker_undecided": "both_checker_undecided",
    "checker_other": "both_checker_other",
    "killed": "both_killed",
}

CSV_COLUMNS = (
    "program",
    "in_suite",
    "in_manifest",
    "expected_rejection",
    "must_decide",
    "outcome",
    "old_outcome",
    "old_checker_verdict",
    "old_rejection_kind",
    "old_target_match",
    "old_signature_sha256",
    "old_detail",
    "old_suite_max_pass_count",
    "new_outcome",
    "new_checker_verdict",
    "new_rejection_kind",
    "new_target_match",
    "new_signature_sha256",
    "new_detail",
    "new_suite_max_pass_count",
    "flags",
    "fixture_sha256",
)


def load_suite_pass_counts(paths):
    """Take the maximum over all recorded executions of each search and fixture."""
    counts = {}
    for path in paths:
        with open(path, encoding="utf-8", errors="replace") as log:
            for lineno, line in enumerate(log, 1):
                if not line.startswith("INVARGENT_PASS_COUNT"):
                    continue
                record = SUITE_PASS_RECORD.fullmatch(line.rstrip("\n"))
                if record is None:
                    raise ValueError(f"{path}:{lineno}: malformed fixture pass count")
                search, fixture, count = record.groups()
                key = (search, fixture)
                counts[key] = max(counts.get(key, 0), int(count))
    return counts


def parse_fixture_listing(text):
    """Parse tab-separated output of `CheckProgramFlags.exe --list` (fail closed)."""
    lines = text.splitlines()
    if not lines:
        raise ValueError("empty fixture listing")
    header = lines[0].split("\t")
    if header != LISTING_HEADER:
        raise ValueError(f"unexpected fixture listing header: {header!r}")
    fixtures = []
    seen = set()
    for lineno, line in enumerate(lines[1:], 2):
        parts = line.split("\t")
        if len(parts) != len(LISTING_HEADER):
            raise ValueError(f"fixture listing line {lineno}: expected {len(LISTING_HEADER)} columns")
        row = dict(zip(LISTING_HEADER, parts))
        name = row["program"]
        if not name or name != name.strip():
            raise ValueError(f"fixture listing line {lineno}: invalid program name {name!r}")
        if name in seen:
            raise ValueError(f"fixture listing line {lineno}: duplicate program {name!r}")
        if row["in_suite"] not in VALID_IN_SUITE:
            raise ValueError(f"fixture listing line {lineno}: invalid in_suite {row['in_suite']!r}")
        if row["in_manifest"] not in VALID_BOOL_CELL:
            raise ValueError(f"fixture listing line {lineno}: invalid in_manifest {row['in_manifest']!r}")
        if row["must_decide"] not in VALID_BOOL_CELL:
            raise ValueError(f"fixture listing line {lineno}: invalid must_decide {row['must_decide']!r}")
        row["flags"] = ev.normalize_flags(row["flags"])
        seen.add(name)
        fixtures.append(row)
    if not fixtures:
        raise ValueError("fixture listing contains no fixtures")
    return fixtures


def load_fixtures(
    check_flags_exe=CHECK_FLAGS_EXE,
    suite_path=SUITE_SOURCE,
    manifest_path=MANIFEST_PATH,
):
    """Invoke `CheckProgramFlags.exe --list` and return parsed fixture rows."""
    if not os.path.exists(check_flags_exe):
        raise FileNotFoundError(
            f"{check_flags_exe} is missing; build it with `dune build src/CheckProgramFlags.exe`"
        )
    proc = subprocess.run(
        [check_flags_exe, "--list", suite_path, manifest_path],
        cwd=ev.ROOT,
        capture_output=True,
        text=True,
        timeout=30,
    )
    if proc.returncode != 0:
        msg = (proc.stderr or proc.stdout).strip()
        raise RuntimeError(f"CheckProgramFlags --list failed (exit {proc.returncode}): {msg}")
    return parse_fixture_listing(proc.stdout)


def select_fixtures(fixtures, *, scope="all", programs=None):
    """Filter fixtures by scope (`all`, `suite`, `manifest`) and optional names."""
    if scope == "all":
        scoped = list(fixtures)
    elif scope == "suite":
        scoped = [f for f in fixtures if f["in_suite"] == "active"]
    elif scope == "manifest":
        scoped = [f for f in fixtures if f["in_manifest"] == "1"]
    else:
        raise ValueError(f"unknown scope {scope!r}")
    if programs:
        by_name = {f["program"]: f for f in scoped}
        unknown = [p for p in programs if p not in by_name]
        if unknown:
            raise ValueError(
                f"unknown fixture(s) for scope {scope!r}: {', '.join(unknown)}"
            )
        seen = set()
        selected = []
        for p in programs:
            if p not in seen:
                seen.add(p)
                selected.append(by_name[p])
        scoped = selected
    if not scoped:
        raise ValueError(f"no fixtures selected for scope {scope!r}")
    return scoped


def classify_run(status, out, signature, flags, target_text):
    """Classify one CLI invocation's output and optional `.gadti` signature."""
    base = {
        "outcome": "",
        "checker_verdict": "",
        "rejection_kind": "",
        "target_match": "",
        "normalized_signature": None,
        "signature_sha256": "",
        "detail": "",
    }
    if status is None:
        base["outcome"] = "timeout"
        return base
    if status < 0:
        base["outcome"] = "killed"
        base["detail"] = f"signal {-status}"
        return base
    if status == 0:
        if signature is None:
            base["outcome"] = "error"
            base["detail"] = "exit 0 without .gadti output"
            return base
        norm = ev.normalize(signature)
        base["outcome"] = "accepts"
        if "-no_check" not in flags:
            base["checker_verdict"] = "accepted"
        if target_text is None:
            base["target_match"] = "no target"
        else:
            base["target_match"] = ("yes" if ev.signature_tokens(signature) ==
                                    ev.signature_tokens(target_text) else "no")
        base["normalized_signature"] = norm
        base["signature_sha256"] = ev.signature_sha256(norm)
        return base

    first_nonempty = next((line.strip() for line in out.splitlines() if line.strip()), "")
    if first_nonempty and CLI_OPTION_ERROR.fullmatch(first_nonempty):
        base["outcome"] = "error"
        base["detail"] = first_nonempty[:160]
        return base

    headline, verdict = ev.checker_failure(out)
    if headline is not None:
        if verdict:
            base["outcome"] = "checker_" + verdict
            base["checker_verdict"] = verdict
        elif verdict == "":
            base["outcome"] = "checker_other"
        else:
            base["outcome"] = "error"
        base["detail"] = headline[:160]
        return base

    base["outcome"] = "rejects"
    base["rejection_kind"] = ev.classify_rejection(out)
    base["detail"] = ev.rejection_detail(out)
    return base


def classify_pair(old_res, new_res):
    """Combine old-search and new-search classifications into one parity class."""
    old_o = old_res["outcome"]
    new_o = new_res["outcome"]
    if old_o == "error" or new_o == "error":
        return "tool_error"
    if old_o == "accepts" and new_o == "accepts":
        if old_res["normalized_signature"] == new_res["normalized_signature"]:
            return "same_type"
        return "different_type"
    if old_o == "accepts":
        return "new_" + new_o
    if new_o == "accepts":
        return "old_" + old_o
    if old_o == new_o:
        return BOTH_SAME_CLASS.get(old_o, f"both_fail:{old_o}_vs_{new_o}")
    return f"both_fail:{old_o}_vs_{new_o}"


def run_single(compiler, name, raw_bytes, flags, check_timeout, infer_timeout, extra_flags, target_text):
    """Run one search variant on fixture bytes in an isolated scratch directory."""
    with tempfile.TemporaryDirectory(prefix=f"invargent-parity-{name}-") as work:
        gadt = name + ".gadt"
        with open(os.path.join(work, gadt), "wb") as f:
            f.write(raw_bytes)
        cmd = ev.checked_invargent_cmd(
            compiler, [], flags, gadt, SimpleNamespace(check_timeout=check_timeout)
        )
        # Keep variant flags after the fixture flags and timeout, just before the input.
        cmd[-1:-1] = extra_flags
        status, out, _ = ev.run(cmd, infer_timeout, cwd=work)
        gadti_path = os.path.join(work, name + ".gadti")
        signature = ev.read_text(gadti_path, newline="") if os.path.exists(gadti_path) else None
    return classify_run(status, out, signature, flags, target_text)


def run_fixture_pair(fixture, *, compiler, infer_timeout, check_timeout, examples_dir=ev.EXAMPLES):
    """Run old and new search on one fixture and build its CSV row dict."""
    name = fixture["program"]
    gadt_path = os.path.join(examples_dir, name + ".gadt")
    with open(gadt_path, "rb") as f:
        raw_bytes = f.read()
    fhash = hashlib.sha256(raw_bytes).hexdigest()
    target_path = os.path.join(examples_dir, name + ".gadti.target")
    target_text = ev.read_text(target_path, newline="") if os.path.exists(target_path) else None
    flags_str = fixture["flags"]
    flags = flags_str.split() if flags_str else []
    eff_check_timeout = 0 if fixture["must_decide"] == "1" else check_timeout

    old_res = run_single(
        compiler, name, raw_bytes, flags, eff_check_timeout, infer_timeout, [], target_text,
    )
    new_res = run_single(
        compiler, name, raw_bytes, flags, eff_check_timeout, infer_timeout, ["-new_search"], target_text,
    )
    outcome = classify_pair(old_res, new_res)
    return {
        "program": name,
        "in_suite": fixture["in_suite"],
        "in_manifest": fixture["in_manifest"],
        "expected_rejection": fixture["expected_rejection"],
        "must_decide": fixture["must_decide"],
        "outcome": outcome,
        "old_outcome": old_res["outcome"],
        "old_checker_verdict": old_res["checker_verdict"],
        "old_rejection_kind": old_res["rejection_kind"],
        "old_target_match": old_res["target_match"],
        "old_signature_sha256": old_res["signature_sha256"],
        "old_detail": old_res["detail"],
        "new_outcome": new_res["outcome"],
        "new_checker_verdict": new_res["checker_verdict"],
        "new_rejection_kind": new_res["rejection_kind"],
        "new_target_match": new_res["target_match"],
        "new_signature_sha256": new_res["signature_sha256"],
        "new_detail": new_res["detail"],
        "flags": flags_str,
        "fixture_sha256": fhash,
    }


def _failure_bucket(outcome):
    if outcome.startswith("new_"):
        return "old_accepts_new_fails"
    if outcome.startswith("old_"):
        return "new_accepts_old_fails"
    if outcome.startswith("both_"):
        return "both_fail"
    return "other"


def format_summary(rows, *, scope="all"):
    """Format human-readable parity counts for stdout."""
    counts = collections.Counter(r["outcome"] for r in rows)
    suite_counts = collections.Counter(r["in_suite"] for r in rows)
    lines = []
    parts = [f"{len(rows)} fixtures"]
    if scope == "all":
        parts.append(
            f"active={suite_counts['active']}, todo={suite_counts['todo']}, "
            f"manifest_only={suite_counts['none']}"
        )
    else:
        parts.append(f"scope={scope}")
    lines.append(f"Parity tally ({'; '.join(parts)})")
    lines.append(f"  same_type: {counts['same_type']}")
    lines.append(f"  different_type: {counts['different_type']}")

    failed_rows = [r for r in rows if r["outcome"] not in ("same_type", "different_type")]
    lines.append(f"  failed: {len(failed_rows)}")
    bucket_labels = (
        ("old_accepts_new_fails", "old accepts, new fails"),
        ("new_accepts_old_fails", "new accepts, old fails"),
        ("both_fail", "both fail"),
        ("other", "other / tool_error"),
    )
    for bucket_key, heading in bucket_labels:
        sub = collections.Counter(
            r["outcome"] for r in failed_rows if _failure_bucket(r["outcome"]) == bucket_key
        )
        if sub:
            lines.append(f"    {heading}: {sum(sub.values())}")
            for cls in sorted(sub):
                lines.append(f"      {cls}: {sub[cls]}")

    lines.append("Target matches (among accepted):")
    for side in ("old", "new"):
        accepted = [r for r in rows if r[f"{side}_outcome"] == "accepts"]
        tm = collections.Counter(r[f"{side}_target_match"] for r in accepted)
        lines.append(
            f"  {side}: {tm['yes']} yes, {tm['no']} no, "
            f"{tm['no target']} no target ({len(accepted)} accepted)"
        )

    er_rows = [r for r in rows if r["expected_rejection"]]
    if er_rows:
        er_counts = collections.Counter(r["outcome"] for r in er_rows)
        summary = ", ".join(f"{cls}={er_counts[cls]}" for cls in sorted(er_counts))
        lines.append(f"Expected rejections ({len(er_rows)} listed): {summary}")

    if scope == "all":
        subsets = (
            ("active suite", [r for r in rows if r["in_suite"] == "active"]),
            ("todo", [r for r in rows if r["in_suite"] == "todo"]),
            ("manifest_only", [r for r in rows if r["in_suite"] == "none"]),
            ("manifest (programs.tsv)", [r for r in rows if r["in_manifest"] == "1"]),
        )
        lines.append("By subset:")
        for label, sub in subsets:
            if not sub:
                continue
            sc = collections.Counter(r["outcome"] for r in sub)
            detail = ", ".join(f"{cls}={sc[cls]}" for cls in sorted(sc))
            lines.append(f"  {label} ({len(sub)}): {detail}")

    return "\n".join(lines)


def write_csv(path, rows, header_lines):
    parent = os.path.dirname(os.path.abspath(path))
    if parent:
        os.makedirs(parent, exist_ok=True)
    with open(path, "w", encoding="utf-8", newline="") as f:
        for line in header_lines:
            f.write("# " + line + "\n")
        w = csv.DictWriter(f, fieldnames=list(CSV_COLUMNS))
        w.writeheader()
        for row in rows:
            w.writerow(row)


def limits_header(infer_timeout, check_timeout):
    return (
        f"limits: InvarGenT {infer_timeout} s per run, "
        f"{ev.format_checker_limit(check_timeout)} "
        f"(must_decide: -check_timeout 0)"
    )


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "programs",
        nargs="*",
        help="optional fixture names to run (within the chosen --scope)",
    )
    ap.add_argument(
        "--scope",
        choices=("all", "suite", "manifest"),
        default="all",
        help="fixture set to run: all (suite union manifest, default), "
             "suite (active InvarGenTTest fixtures), or manifest (programs.tsv)",
    )
    ap.add_argument(
        "--out",
        metavar="CSV_PATH",
        help="optional path to write the per-fixture CSV (pairable by compare.py)",
    )
    ap.add_argument(
        "--suite-log",
        action="append",
        default=[],
        metavar="PATH",
        help="read pass counts from a suite log made with INVARGENT_PASS_COUNTS=1 (repeatable)",
    )
    ap.add_argument(
        "--compiler",
        help=f"path to invargent executable (default: {ev.EXE})",
    )
    ap.add_argument(
        "--no-build",
        action="store_true",
        help="skip `dune build`; require the needed executables to exist",
    )
    ap.add_argument(
        "--jobs",
        type=int,
        default=4,
        help="number of fixtures to run in parallel (default: 4)",
    )
    ap.add_argument(
        "--infer-timeout",
        type=int,
        default=180,
        help="per-run wall-clock timeout in seconds (default: 180)",
    )
    ap.add_argument(
        "--check-timeout",
        type=int,
        default=ev.DEFAULT_CHECK_TIMEOUT_MS,
        help=f"default -check_timeout in ms for non-must_decide fixtures "
             f"(default: {ev.DEFAULT_CHECK_TIMEOUT_MS}; 0 uses rlimit alone)",
    )
    args = ap.parse_args(argv)
    if args.jobs < 1:
        ap.error("--jobs must be at least 1")
    if args.infer_timeout < 1:
        ap.error("--infer-timeout must be at least 1")
    if args.check_timeout < 0:
        ap.error("--check-timeout must be non-negative")
    if args.out and os.path.isdir(args.out):
        ap.error(f"--out must be a file path, not a directory: {args.out}")

    compiler = os.path.abspath(args.compiler) if args.compiler else ev.EXE
    if not args.no_build:
        targets = ["src/CheckProgramFlags.exe"]
        if not args.compiler:
            targets.append("src/Main.exe")
        try:
            subprocess.run(
                ["dune", "build"] + targets,
                cwd=ev.ROOT,
                check=True,
                stderr=subprocess.DEVNULL,
            )
        except (OSError, subprocess.CalledProcessError) as e:
            print(f"error: dune build failed: {e}", file=sys.stderr)
            return 1

    if not os.path.exists(compiler):
        print(f"error: compiler executable not found: {compiler}", file=sys.stderr)
        return 1

    try:
        all_fixtures = load_fixtures()
        selected = select_fixtures(all_fixtures, scope=args.scope, programs=args.programs)
        pass_counts = load_suite_pass_counts(args.suite_log)
    except (OSError, ValueError, RuntimeError) as e:
        print(f"error: {e}", file=sys.stderr)
        return 1

    missing = [
        f["program"] for f in selected
        if not os.path.exists(os.path.join(ev.EXAMPLES, f["program"] + ".gadt"))
    ]
    if missing:
        print(
            f"error: missing fixture file(s) under examples/: {', '.join(missing)}",
            file=sys.stderr,
        )
        return 1

    revision = "unknown (external --compiler)" if args.compiler else None
    tc = ev.toolchain(None, compiler=compiler, revision=revision)
    header_lines = tc + [
        f"scope: {args.scope}",
        limits_header(args.infer_timeout, args.check_timeout),
    ]

    results = {}
    try:
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            futures = {
                pool.submit(
                    run_fixture_pair,
                    f,
                    compiler=compiler,
                    infer_timeout=args.infer_timeout,
                    check_timeout=args.check_timeout,
                ): f["program"]
                for f in selected
            }
            for fut in concurrent.futures.as_completed(futures):
                name = futures[fut]
                results[name] = fut.result()
    except OSError as e:
        print(f"error: failed running compiler: {e}", file=sys.stderr)
        return 1

    ordered = [results[f["program"]] for f in selected]
    for row in ordered:
        for search in ("old", "new"):
            row[f"{search}_suite_max_pass_count"] = pass_counts.get((search, row["program"]), "")
    if args.out:
        try:
            write_csv(args.out, ordered, header_lines)
        except OSError as e:
            print(f"error: failed writing {args.out}: {e}", file=sys.stderr)
            return 1

    print(format_summary(ordered, scope=args.scope))
    if args.out:
        print(f"Wrote {args.out}", file=sys.stderr)

    tool_errors = [r["program"] for r in ordered if r["outcome"] == "tool_error"]
    if tool_errors:
        print(
            f"error: tool error on fixture(s): {', '.join(tool_errors)}",
            file=sys.stderr,
        )
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())

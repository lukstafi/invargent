#!/usr/bin/env python3
"""Tally the fixture corpus under the native search.

Reads the live fixture list, per-fixture compiler flags, `expected_rejections`,
and `must_decide` from `src/InvarGenTTest.ml` and `bench/programs.tsv` through
`src/CheckProgramFlags.exe --list`, failing closed on any flag mismatch, unknown
tag, or malformed suite definition.

For each selected fixture, runs `invargent -no_verif -no_ml` once in a fresh
temporary directory under the fixture's flags, per-run wall-clock timeout
(`--infer-timeout`), and checker timeout (`--check-timeout`; `must_decide`
fixtures always use `-check_timeout 0`, matching `InvarGenTTest.ml`).
The CSV keeps the historical schema (`CSV_COLUMNS`) with `# search: new` and
empty `old_*` columns so `compare.py` can pair new tallies with archived
`both`/`new` parity CSVs. The row's `outcome` is the search's own outcome, with
`error` reported as `tool_error`.
When the checker refutes a fixture listed in `expected_rejections`, the tally
runs the compiler once more with `-no_check` and records in `new_target_match`
whether the unchecked signature matches the target. A refuted fixture that is
not listed, or an undecided one, gets no second run. A tool error in the second
run keeps the checked verdict, adds the error to `new_detail`, and makes the
row a `tool_error`.

Reads only the process exit status, stdout/stderr (`Checker: [refuted]`,
`Checker: [undecided]`, legacy `Checker:` verdict headlines, and
`evaluate.classify_rejection`), the generated `<program>.gadti`, and
`examples/<program>.gadti.target` when present. On a nonzero exit it uses
`evaluate.checker_failure` to distinguish verdicts from tool errors such as
missing solvers or broken solver protocols. Compares each accepted signature
with its target using `evaluate.signature_tokens`, as in `results.csv`'s
`expected_type`, and hashes signatures after collapsing whitespace.
A CLI option error is read from stderr alone, and only when stdout is empty:
OCaml `Arg` reports it before the compiler writes anything to stdout. Every
stderr line is matched against `Arg`'s three error forms, so a runtime warning
printed before the error does not hide it. Stdout carries the compiler's
program output and is never read for option errors, so a lookalike line there
classifies as it would without the option-error check. Once stdout is
nonempty the compiler is past option parsing, so a lookalike on stderr (a
solver the checker runs shares it) cannot override a checker verdict either.
Deliberately does not compile or run exported OCaml, run CHC
solvers, execute inline unit tests in `InvarGenTTest.ml`, select a retired
search backend, or write any file inside the checkout unless `--out` points
there.

The separate `classify-suite` command reads archived OUnit 2 logs without
launching a compiler, joining reviewed classifications to cases that passed in
the first log and failed in the second. It reads only the OUnit 2 coordinator's
final InvarGenT summary (pass, failure, error and todo-as-skip records and
their counters) and the exact TSV schema `case<TAB>classification<TAB>evidence`.
It ignores worker events, assertion text, backtraces, timings and other Dune
test output. It rejects incomplete summaries, unsupported result kinds and
missing or stale classifications.

The optional suite pass-count files contain only records of the form
`old|new<TAB>fixture<TAB>case<TAB>budget<TAB>count`, with a nonnegative
integer budget and count.
The fixture key is an example basename or a `bench/floor/` key. The writer
omits the `.gadt` suffix. The case is the suite case's label, nonempty and free of
tabs and line breaks. The budget is the iteration budget the case set for its searches.
The tally accepts only these records as pass-count input and populates only the
`new_suite_*` columns. It rejects malformed records, including the three-field
records written before the case and budget were recorded.

Exits non-zero on tool or input errors (build failure, missing binary/fixture,
malformed listing, compiler launch failure, CLI option errors, checker solver
infrastructure failures, or exit 0 without `.gadti`). Whenever `--compiler` or
`--no-build` is given (any run using a binary this invocation did not build),
probes `[compiler, "-help"]` before running fixtures and fails closed on
non-zero exit, timeout, or an advertised `-old_search` or `-new_search` option
so a dual-search binary (including one whose default is the legacy backend)
cannot be labeled as `# search: new`; pre-dual-search binaries that predate
both options are indistinguishable by `-help` alone and lie outside this check.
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
RETIRED_SEARCH_HELP_FLAG = re.compile(r"(?:^|\s)(-old_search|-new_search)(?:\s|$)")
SUITE_PASS_RECORD = re.compile(
    r"(old|new)\t((?:bench/floor/)?[A-Za-z0-9_.-]+)\t([^\t\r\n]+)\t([0-9]+)\t([0-9]+)\n"
)
LEGACY_SUITE_PASS_RECORD = re.compile(
    r"(old|new)\t((?:bench/floor/)?[A-Za-z0-9_.-]+)\t([0-9]+)\n"
)
OUNIT_COORDINATOR = re.compile(r"\d{4}-\d{2}-\d{2}T\S+ \S+#00 ([IEW]): (.*)")
OUNIT_RESULTS = (
    ("pass", "I", re.compile(r"Test (InvarGenT:.+) is successful\.")),
    ("failure", "E", re.compile(r"Test (InvarGenT:.+) has failed\.")),
    ("error", "E", re.compile(r"Test (InvarGenT:.+) exited with an error\.")),
    ("skip", "W", re.compile(r"Skip test (InvarGenT:.+?): todo: .+\.")),
)
OUNIT_COUNTER = re.compile(r"(Cases|Tried|Errors|Failures|Skip|Todo|Timeout): ([0-9]+)\.")
SUITE_CLASS_COLUMNS = ("case", "classification", "evidence")
SUITE_CLASSES = frozenset({
    "missing piece", "recorded requirement", "new search bug", "old answer wrong",
})

RESULT_FIELDS = (
    "outcome", "checker_verdict", "rejection_kind", "target_match", "signature_sha256", "detail",
)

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
    "old_suite_max_pass_case",
    "old_suite_max_pass_budget",
    "old_suite_pass_headroom",
    "new_outcome",
    "new_checker_verdict",
    "new_rejection_kind",
    "new_target_match",
    "new_signature_sha256",
    "new_detail",
    "new_suite_max_pass_count",
    "new_suite_max_pass_case",
    "new_suite_max_pass_budget",
    "new_suite_pass_headroom",
    "flags",
    "fixture_sha256",
)


def load_suite_pass_counts(paths):
    """Keep, for each search and fixture, the record with the largest count.

    The kept record supplies its case and budget. Among records with equal
    counts, the smaller budget wins, then the case label that sorts first.
    """
    counts = {}
    for path in paths:
        with open(path, encoding="utf-8") as records:
            for lineno, line in enumerate(records, 1):
                record = SUITE_PASS_RECORD.fullmatch(line)
                if record is None:
                    if LEGACY_SUITE_PASS_RECORD.fullmatch(line):
                        raise ValueError(
                            f"{path}:{lineno}: fixture pass count lacks its case and budget"
                        )
                    raise ValueError(f"{path}:{lineno}: malformed fixture pass count")
                search, fixture, case, budget, count = record.groups()
                entry = SimpleNamespace(count=int(count), case=case, budget=int(budget))
                key = (search, fixture)
                kept = counts.get(key)
                rank = (-entry.count, entry.budget, entry.case)
                if kept is None or rank < (-kept.count, kept.budget, kept.case):
                    counts[key] = entry
    return counts


def suite_pass_cells(entry):
    """CSV cells for one search's kept record, or empty cells without one."""
    if entry is None:
        return {"max_pass_count": "", "max_pass_case": "", "max_pass_budget": "",
                "pass_headroom": ""}
    return {
        "max_pass_count": entry.count,
        "max_pass_case": entry.case,
        "max_pass_budget": entry.budget,
        "pass_headroom": entry.budget - entry.count,
    }


def read_ounit_summary(path):
    results = {}
    counts = {}
    in_summary = False
    with open(path, encoding="utf-8") as log:
        for line in log:
            event = OUNIT_COORDINATOR.fullmatch(line.rstrip("\n"))
            if event is None:
                continue
            level, message = event.groups()
            if level == "I" and message == "Summary:":
                if in_summary:
                    raise ValueError(f"{path}: multiple OUnit summaries")
                in_summary = True
            if not in_summary:
                continue
            counter = OUNIT_COUNTER.fullmatch(message) if level == "I" else None
            if counter is not None:
                name, count = counter.groups()
                if name in counts:
                    raise ValueError(f"{path}: duplicate OUnit counter {name}")
                counts[name] = int(count)
            for status, event_level, pattern in OUNIT_RESULTS:
                result = pattern.fullmatch(message) if level == event_level else None
                if result is not None:
                    case = result[1]
                    if case in results:
                        raise ValueError(f"{path}: duplicate OUnit result for {case}")
                    results[case] = status
                    break
    totals = collections.Counter(results.values())
    expected = {
        "Cases": len(results), "Tried": len(results),
        "Errors": totals["error"], "Failures": totals["failure"],
        "Skip": totals["skip"], "Todo": 0, "Timeout": 0,
    }
    if not results or counts != expected:
        raise ValueError(f"{path}: incomplete or unsupported OUnit summary")
    return results


def read_suite_classifications(path):
    with open(path, encoding="utf-8", newline="") as source:
        rows = csv.DictReader(source, delimiter="\t", quoting=csv.QUOTE_NONE)
        if rows.fieldnames != list(SUITE_CLASS_COLUMNS):
            raise ValueError(f"{path}: expected TSV columns {', '.join(SUITE_CLASS_COLUMNS)}")
        classifications = {}
        for row in rows:
            case = row["case"]
            if (None in row or not case or case in classifications
                    or row["classification"] not in SUITE_CLASSES
                    or not (row["evidence"] or "").strip()):
                raise ValueError(f"{path}:{rows.line_num}: invalid or duplicate classification")
            classifications[case] = row
    return classifications


def classify_suite(argv):
    parser = argparse.ArgumentParser(prog="parity_tally.py classify-suite", description=(
        "Join new-only failures in two complete OUnit summaries to reviewed classifications."
    ))
    parser.add_argument("old_log")
    parser.add_argument("new_log")
    parser.add_argument("classifications")
    parser.add_argument("--out", required=True, help="path for the per-case CSV")
    args = parser.parse_args(argv)
    try:
        old = read_ounit_summary(args.old_log)
        new = read_ounit_summary(args.new_log)
        if old.keys() != new.keys():
            raise ValueError("OUnit summaries contain different case paths")
        failures = {case for case in old if old[case] == "pass" and new[case] in ("error", "failure")}
        classifications = read_suite_classifications(args.classifications)
        if classifications.keys() != failures:
            missing = ", ".join(sorted(failures - classifications.keys()))
            stale = ", ".join(sorted(classifications.keys() - failures))
            raise ValueError(f"classification coverage differs\nmissing: {missing}\nstale: {stale}")
        columns = ("case", "old_result", "new_result", "classification", "evidence")
        with open(args.out, "w", encoding="utf-8", newline="") as output:
            writer = csv.DictWriter(output, fieldnames=columns, lineterminator="\n")
            writer.writeheader()
            for case in sorted(failures):
                writer.writerow(dict(classifications[case], old_result=old[case], new_result=new[case]))
    except (OSError, ValueError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1
    print(f"Wrote {len(failures)} classifications to {args.out}", file=sys.stderr)
    return 0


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
    check_flags_exe=None,
    suite_path=None,
    manifest_path=None,
):
    """Invoke `CheckProgramFlags.exe --list` and return parsed fixture rows."""
    if check_flags_exe is None:
        check_flags_exe = CHECK_FLAGS_EXE
    if suite_path is None:
        suite_path = SUITE_SOURCE
    if manifest_path is None:
        manifest_path = MANIFEST_PATH
    if not os.path.exists(check_flags_exe):
        raise FileNotFoundError(
            f"{check_flags_exe} is missing; build it with `dune build src/CheckProgramFlags.exe`"
        )
    proc = subprocess.run(
        [check_flags_exe, "--list", suite_path, manifest_path],
        cwd=ev.ROOT,
        capture_output=True,
        timeout=30,
    )
    stdout = ev.decode_output(proc.stdout)
    stderr = ev.decode_output(proc.stderr)
    if proc.returncode != 0:
        msg = (stderr or stdout).strip()
        raise RuntimeError(f"CheckProgramFlags --list failed (exit {proc.returncode}): {msg}")
    return parse_fixture_listing(stdout)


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


def classify_run(status, out, signature, flags, target_text, err=""):
    """Classify one CLI invocation's output and optional `.gadti` signature.

    `out` is the compiler's stdout and `err` its stderr. `Arg` reports an
    option error on stderr before the compiler writes to stdout, so `err` is
    searched for one, on every line, only when `out` is empty.
    """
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

    option_error = None if out.strip() else next(
        (line.strip() for line in err.splitlines()
         if CLI_OPTION_ERROR.fullmatch(line.strip())), None)
    if option_error is not None:
        base["outcome"] = "error"
        base["detail"] = option_error[:160]
        return base

    out = ev.join_output(out, err)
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


def run_single(compiler, name, raw_bytes, flags, check_timeout, infer_timeout, extra_flags, target_text):
    """Run one compiler invocation on fixture bytes in an isolated scratch directory."""
    with tempfile.TemporaryDirectory(prefix=f"invargent-parity-{name}-") as work:
        gadt = name + ".gadt"
        with open(os.path.join(work, gadt), "wb") as f:
            f.write(raw_bytes)
        cmd = ev.checked_invargent_cmd(
            compiler, [], flags, gadt, SimpleNamespace(check_timeout=check_timeout),
            trailing_flags=extra_flags,
        )
        status, out, err, _ = ev.run_split(cmd, infer_timeout, cwd=work)
        gadti_path = os.path.join(work, name + ".gadti")
        signature = ev.read_text(gadti_path, newline="") if os.path.exists(gadti_path) else None
    return classify_run(
        status, out, signature, list(flags) + list(extra_flags), target_text, err=err,
    )


def unchecked_target_match(compiler, name, raw_bytes, flags, check_timeout, infer_timeout,
                           target_text):
    """Compare a refuted fixture's unchecked signature with its target.

    Returns the `target_match` of a `-no_check` run, or `no answer: <outcome>`
    when that run does not accept, and the run's error detail, or None when
    it raised no tool error.
    """
    res = run_single(
        compiler, name, raw_bytes, flags, check_timeout, infer_timeout,
        ["-no_check"], target_text,
    )
    error = (res["detail"] or "tool error") if res["outcome"] == "error" else None
    if res["outcome"] != "accepts":
        return "no answer: " + res["outcome"], error
    return res["target_match"], error


def run_fixture_pair(fixture, *, compiler, infer_timeout, check_timeout, examples_dir=None):
    """Run the compiler on one fixture and build its CSV row dict."""
    if examples_dir is None:
        examples_dir = ev.EXAMPLES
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

    rerun_error = False
    res = run_single(
        compiler, name, raw_bytes, flags, eff_check_timeout, infer_timeout,
        (), target_text,
    )
    if fixture["expected_rejection"] and res["outcome"] == "checker_refuted":
        res["target_match"], error = unchecked_target_match(
            compiler, name, raw_bytes, flags, eff_check_timeout, infer_timeout,
            target_text,
        )
        if error is not None:
            # The checked verdict stands; the rerun's tool error fails the tally.
            res["detail"] = f"{res['detail']}; -no_check rerun: {error}"[:320]
            rerun_error = True
    if rerun_error or res["outcome"] == "error":
        outcome = "tool_error"
    else:
        outcome = res["outcome"]
    row = {
        "program": name,
        "in_suite": fixture["in_suite"],
        "in_manifest": fixture["in_manifest"],
        "expected_rejection": fixture["expected_rejection"],
        "must_decide": fixture["must_decide"],
        "outcome": outcome,
        "flags": flags_str,
        "fixture_sha256": fhash,
    }
    for field in RESULT_FIELDS:
        row[f"old_{field}"] = ""
        row[f"new_{field}"] = res[field]
    return row


def format_summary(rows, *, scope="all"):
    """Format human-readable corpus tally counts for stdout."""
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
    lines.append(f"Corpus tally ({'; '.join(parts)})")
    for cls in sorted(counts):
        lines.append(f"  {cls}: {counts[cls]}")

    lines.append("Target matches (among accepted):")
    accepted = [r for r in rows if r["new_outcome"] == "accepts"]
    tm = collections.Counter(r["new_target_match"] for r in accepted)
    lines.append(
        f"  new: {tm['yes']} yes, {tm['no']} no, "
        f"{tm['no target']} no target ({len(accepted)} accepted)"
    )

    er_rows = [r for r in rows if r["expected_rejection"]]
    if er_rows:
        er_counts = collections.Counter(r["outcome"] for r in er_rows)
        summary = ", ".join(f"{cls}={er_counts[cls]}" for cls in sorted(er_counts))
        lines.append(f"Expected rejections ({len(er_rows)} listed): {summary}")
        lines.append("Unchecked target matches (among refuted expected rejections):")
        refuted = [r for r in er_rows if r["new_outcome"] == "checker_refuted"]
        tm = collections.Counter(r["new_target_match"] for r in refuted)
        detail = ", ".join(f"{m}={tm[m]}" for m in sorted(tm)) or "none"
        lines.append(f"  new: {detail} ({len(refuted)} refuted)")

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
    # Keep `path` unnormalized so `os.makedirs` follows symlinks before `..`
    # in the same traversal order as `open()` and `evaluate._repo_relpath()`.
    parent = os.path.dirname(path)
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


def check_single_search_compiler(compiler):
    """Fail closed when a prebuilt compiler advertises a retired search flag or fails `-help`."""
    status, out, err, _ = ev.run_split([compiler, "-help"], 10)
    if status is None:
        raise RuntimeError(f"compiler timed out on -help: {compiler}")
    if status != 0:
        detail = ev.join_output(out, err).strip()
        suffix = f": {detail[:160]}" if detail else ""
        raise RuntimeError(
            f"compiler failed -help (exit {status}): {compiler}{suffix}"
        )
    match = RETIRED_SEARCH_HELP_FLAG.search(ev.join_output(out, err))
    if match is not None:
        raise RuntimeError(
            f"compiler exposes retired {match.group(1)} option (dual-search binary): {compiler}; "
            f"use a post-#350 single-search compiler"
        )


def find_out_input_collision(out_path, selected, suite_pass_counts, compiler,
                             *, examples_dir=None):
    """Return the tally input or protected tree aliased by `out_path`, or None."""
    if examples_dir is None:
        examples_dir = ev.EXAMPLES
    inputs = list(suite_pass_counts)
    for fixture in selected:
        name = fixture["program"]
        inputs.append(os.path.join(examples_dir, name + ".gadt"))
        inputs.append(os.path.join(examples_dir, name + ".gadti.target"))
    inputs.extend([
        os.path.join(ev.ROOT, "src", "InvarGenTTest.ml"),
        os.path.join(ev.ROOT, "bench", "programs.tsv"),
        os.path.join(ev.ROOT, "dune"),
        os.path.join(ev.ROOT, "dune-project"),
        CHECK_FLAGS_EXE,
        compiler,
        os.path.abspath(__file__),
        os.path.abspath(ev.__file__),
    ])
    return ev.find_output_collision(
        out_path,
        inputs=inputs,
        protected_dirs=(examples_dir, os.path.join(ev.ROOT, "src")),
    )


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    if argv[:1] == ["classify-suite"]:
        return classify_suite(argv[1:])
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
        "--suite-pass-counts",
        action="append",
        default=[],
        metavar="PATH",
        help="read pass counts from a file written by the test suite (repeatable)",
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
        pass_counts = load_suite_pass_counts(args.suite_pass_counts)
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

    if args.out:
        collision = find_out_input_collision(
            args.out, selected, args.suite_pass_counts, compiler,
        )
        if collision is not None:
            print(
                f"error: --out {args.out} aliases tally input {collision}",
                file=sys.stderr,
            )
            return 1

    if args.compiler or args.no_build:
        try:
            check_single_search_compiler(compiler)
        except (OSError, RuntimeError) as e:
            print(f"error: {e}", file=sys.stderr)
            return 1

    revision = "unknown (external --compiler)" if args.compiler else None
    exclude_paths = (args.out,) if args.out else ()
    tc = ev.toolchain(None, compiler=compiler, revision=revision,
                      exclude_paths=exclude_paths)
    header_lines = tc + [
        f"scope: {args.scope}",
        "search: new",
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
        for column, value in suite_pass_cells(None).items():
            row[f"old_suite_{column}"] = value
        entry = pass_counts.get(("new", row["program"]))
        for column, value in suite_pass_cells(entry).items():
            row[f"new_suite_{column}"] = value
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

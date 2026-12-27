#!/usr/bin/env python3
"""Tally the fixture corpus under the native search.

Reads the live fixture list, per-fixture compiler flags, `expected_rejections`,
and `must_decide` through
`CheckProgramFlags.exe --list src/FixtureRegistry.ml bench/programs.tsv`.
The exporter reads literal fixture entries
and verdict lists, and refuses malformed entries, flag mismatches and unknown
tags. It skips inline tests and fixture source bodies. The CSV header records
the registry path and SHA-256 of the complete listing before scope selection.
With `--scope examples`, unions that listing
with every `examples/*.gadt` file on disk so listed fixtures retain their
`CheckProgramFlags` flags and metadata while unlisted examples run with default
empty flags (`in_suite=none`, `in_manifest=0`).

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
whether the unchecked signature matches the target, alongside
`new_unchecked_signature_sha256` (normalized) and
`new_unchecked_exact_signature_sha256` (raw `.gadti` bytes). A refuted fixture
that is not listed, or an undecided one, gets no second run. A tool error in
the second run keeps the checked verdict, adds the error to `new_detail`, and
makes the row a `tool_error`.

Reads only the process exit status, stdout/stderr (`Checker: [refuted]`,
`Checker: [undecided]`, legacy `Checker:` verdict headlines, and
`evaluate.classify_rejection`), the generated `<program>.gadti`, and
`examples/<program>.gadti.target` when present. On a nonzero exit it uses
`evaluate.checker_failure` to distinguish verdicts from tool errors such as
missing solvers or broken solver protocols. Compares each accepted signature
with its target using `evaluate.signature_tokens`, as in `results.csv`'s
`expected_type`, hashes signatures after collapsing whitespace
(`new_signature_sha256`) and over exact `.gadti` bytes
(`new_exact_signature_sha256`), and records `reference_target` and
`reference_sha256` whenever a `.gadti.target` file is read for that verdict.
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

Use trusted CSV destinations. After input and hard-link collision checks,
the writer creates absent files and truncates regular files. Single-run
output follows symlinks. Comparison refuses leaf symlinks for both CSVs.
Plain open delegates FIFOs, devices, descriptor paths and any other special
files to the OS, where opening them may block or fail.

The separate `classify-suite` command reads archived OUnit 2 logs without
launching a compiler, joining reviewed classifications to cases that passed in
the first log and failed in the second. It reads only the OUnit 2 coordinator's
final InvarGenT summary (pass, failure, error and todo-as-skip records and
their counters) and the exact TSV schema `case<TAB>classification<TAB>evidence`.
It ignores worker events, assertion text, backtraces, timings and other Dune
test output. It rejects incomplete summaries, unsupported result kinds and
missing or stale classifications.

Before OUnit forks, --init-suite-counts creates a fresh private TSV at
INVARGENT_PASS_COUNTS. It accepts only an absent leaf in a trusted directory.
Existing files, symlinks, FIFOs, devices, descriptors and other occupied
paths fail exclusive creation. Shards append to that file. Keep the path,
checkout and builds stable throughout collection and tallying.

The first line of each suite TSV is the suite-v1 header below. It records
the clean suite source revision, SHA-256 of the sibling Main.exe and the
running Tests.exe, checker timeout, effective slice and JSON argument list.
Only revision, CLI digest and timeout must match the comparison side.
The suite binary and selection describe the run. Different slices may
contribute counts. Following lines contain only records of the form
`old|new<TAB>fixture<TAB>case<TAB>budget<TAB>count`, with a nonnegative
integer budget and count.
The fixture key is an example basename or a `bench/floor/` key. The writer
omits the `.gadt` suffix. The case is the suite case's label, nonempty and free of
tabs and line breaks. The budget is the iteration budget the case set for its searches.
The tally accepts only these records as pass-count input and populates only the
`new_suite_*` columns. It rejects malformed records, including the three-field
records written before the case and budget were recorded.

With `--cli-pass-counts`, the checked invocation adds `-trace` only when the
current side has no new-search suite record. Only complete stderr lines in
Trace.pass format supply counts (decimal pass index, optional restart, retry,
supplier tags in that order, positive pass_count and time in seconds).
Other TRACE lines, stdout, and the unchecked rerun never supply counts.
Without a pass, only a parse or value-restriction rejection identifies a
refusal before search. Interrupted runs and missing or malformed evidence
leave the count unavailable. The optional columns never supply suite budgets.

`--reducer-counts` adds `-reducer_counts` to every selected fixture's flags, on
both sides of a comparison, and records the checked run's report in the
`new_reducer_*` columns. It reads only a complete stderr line in the form that
option prints. The cells are empty when the run printed none, as after a
timeout. A compiler without the option is refused before any fixture runs.

Exits non-zero on tool or input errors (build failure, missing binary/fixture,
malformed listing, compiler launch failure, CLI option errors, checker solver
infrastructure failures, or exit 0 without `.gadti`). Whenever `--compiler`,
`--base-compiler`, `--compare-base`, or `--no-build` uses a binary other than a
freshly built checkout head, probes `[compiler, "-help"]` before running
fixtures and fails closed on non-zero exit, timeout, or an advertised
`-old_search` or `-new_search` option so a dual-search binary (including one
whose default is the legacy backend) cannot be labeled as `# search: new`;
pre-dual-search binaries that predate both options are indistinguishable by
`-help` alone and lie outside this check.

With `--compare-base REV`, extracts `REV` with `git archive` into a temporary
directory, builds its `src/Main.exe` and `src/CheckProgramFlags.exe` there
without touching the worktree's `_build/`, runs the corpus tally on both `REV`
and the worktree, writes `base.csv` and `head.csv` (to `--out DIR` when given,
else a temporary directory), and runs `compare.py --fail-on-diff`. With
`--base-compiler PATH`, compares a prebuilt baseline compiler against the
worktree compiler on the worktree's corpus instead. Both modes exit non-zero
naming each changed or unpaired row when any verdict, interface, input, row
set, schema, or compared metadata differs, or when either side hits a tool
error.

When a run times out on one side of a pair only, both sides of that pair run
once more with `RERUN_FACTOR` times `--infer-timeout`, and the new rows replace
the old ones. If a run times out again, the pair is undecided: the comparison
sets aside the columns the timeout left without an answer and still reports a
change in any other. Both CSV headers then name, as JSON arrays, the pairs rerun
(`timeout_reruns`) and the undecided ones (`undecided`). A comparison whose
only finding is an undecided pair exits 3, so that a compiler that no longer
terminates on a fixture cannot pass. A pair that times out on both sides at
first agrees. A pair with a tool error or a killed run, or one whose checked
verdicts differ while only an unchecked run timed out, is reported at once.

`--add-flag FLAG` and `--drop-flag NAME` (both repeatable) change the flags of
every selected fixture, on both sides of a comparison. FLAG is one compiler
option, with its value after a space when it takes one. NAME is an option name
alone, and dropping it drops its value too. Drops apply before adds. Dropping
an option a fixture lacks leaves that fixture alone, as does adding one it has
with the same value. The header records the overrides as `drop_flags` and
`add_flags`, and each row's `flags` cell holds the flags that ran.
`must_decide` fixtures keep `-check_timeout 0`. The tally refuses, before
running any fixture:
- text other than one option name and at most one value, or a repeated option;
- a valueless option both dropped and added;
- dropping an option that no selected fixture has;
- adding an option that a fixture has with another value (drop it as well);
- adding an option in `RESERVED_FLAGS`;
- adding an option that a compiler under test rejects, or giving it a value
  it does not take, or omitting one it needs;
- overrides with suite pass counts, which come from runs without them.
Fixture flags are read in the same form, and any other form is refused when an
override is given.

`--slice K/N` (a slice of the tally, unrelated to the suite's own slices above)
runs every N-th fixture of the scope from the K-th, in the order of their names.
A comparison divides the names of both sides together, so that a pair never
splits. It takes no fixture names, and N may not exceed the number of fixtures. The `tally_slice` header line records K/N and
the number and SHA-256 of the names that the N slices of that CSV's side hold
together. Flag overrides are checked against the whole scope, so that a slice is
refused only when the whole run would be.

The separate `check-slices` command reads such CSVs, all of one side, and runs no
compiler. It exits 0 only when they are the N slices of one run: each K of N
once, and rows whose names are, without repetition, the names that every header
counts. Their columns must agree, and so must every header line outside
`SLICE_OWN_HEADERS` and `SLICE_BOX_HEADERS`. A line of the second kind may differ
between boxes and is then reported. The compiler's digest may differ only when
each header has a clean revision and says `compiler_source: built`, since
`--no-build` can run a compiler of an older revision. It reads no cell but the
name, so the outcomes, and the exit status of each slice's comparison, remain
the reader's to check.
"""
import argparse
import collections
import concurrent.futures
import csv
import functools
import hashlib
import io
import json
import os
import re
import subprocess
import sys
import tarfile
import tempfile
from types import SimpleNamespace

sys.dont_write_bytecode = True

BENCH_DIR = os.path.dirname(os.path.abspath(__file__))
if BENCH_DIR not in sys.path:
    sys.path.insert(0, BENCH_DIR)

import evaluate as ev  # noqa: E402

CHECK_FLAGS_EXE = os.path.join(ev.ROOT, "_build", "default", "src", "CheckProgramFlags.exe")
FIXTURE_REGISTRY_PATH = os.path.join("src", "FixtureRegistry.ml")
FIXTURE_REGISTRY = os.path.join(ev.ROOT, FIXTURE_REGISTRY_PATH)
MANIFEST_PATH = os.path.join(ev.ROOT, "bench", "programs.tsv")

# A pair that a loaded box splits needs a much longer limit, not a slightly longer one:
# `binary_plus_harder` takes 140 to 190 s of CPU against the default 180 s (#1167).
RERUN_FACTOR = 4

LISTING_HEADER = [
    "program", "in_suite", "in_manifest", "flags", "expected_rejection", "must_decide",
]
VALID_IN_SUITE = frozenset({"active", "todo", "none"})
VALID_BOOL_CELL = frozenset({"0", "1"})
RETIRED_SEARCH_HELP_FLAG = re.compile(r"(?:^|\s)(-old_search|-new_search)(?:\s|$)")
SUITE_HEADER = re.compile(
    r"# suite-v1\tinvargent=([a-f0-9]{40})\tcompiler_sha256=([a-f0-9]{64})"
    r"\ttests_sha256=[a-f0-9]{64}\tcheck_timeout_ms=([0-9]+)"
    r"\tslice=(?:all|[0-9]+/[0-9]+)\targv=([^\t\r\n]+)\n"
)
SUITE_PASS_RECORD = re.compile(
    r"(old|new)\t((?:bench/floor/)?[A-Za-z0-9_.-]+)\t([^\t\r\n]+)\t([0-9]+)\t([0-9]+)\n"
)
LEGACY_SUITE_PASS_RECORD = re.compile(
    r"(old|new)\t((?:bench/floor/)?[A-Za-z0-9_.-]+)\t([0-9]+)\n"
)
TRACE_PASS = re.compile(
    r"TRACE pass [0-9]+(?: restart)?(?: retry)?(?: supplier)?"
    r" pass_count=([1-9][0-9]*) t=[0-9]+\.[0-9]{3}s"
)
REDUCER_REPORT = re.compile(
    r"Pending-row reducer: regions=([0-9]+) infeasible_stops=([0-9]+)"
    r" work=([0-9]+) out_of_fuel=([0-9]+)"
)
FLAG_NAME = re.compile(r"-[A-Za-z][A-Za-z0-9_]*")
# Options `--add-flag` refuses: those the tally passes itself, and those that
# replace the inference run or change the output the tally classifies.
# `bench/test_evaluate.py` lists the options it accepts, and fails on an option
# of the compiler that is in neither list.
RESERVED_FLAGS = {
    "-check_timeout": "use --check-timeout",
    "-trace": "use --cli-pass-counts",
    "-reducer_counts": "use --reducer-counts",
    # Its value is an executable that `--out` could overwrite unnoticed.
    "-check_solver": "the tally runs z3, whose version the header records",
    **dict.fromkeys(("-no_verif", "-no_ml", "-no_check"), "the tally sets it"),
    **dict.fromkeys(
        ("-help", "-list_strategies", "-build_profile", "-verify", "-update", "-no_sig",
         "-overwrite_ml", "-ml_file", "-holes_json", "-check_log", "-horn", "-horn_entry", "-horn_int",
         "-horn_check_answer", "-horn_model", "-show_extypes", "-inform", "-time",
         "-check_verbose", "-reached", "-trace_answers"),
        "it changes what the compiler reads or reports, not how it infers or checks",
    ),
}
PASS_COLUMNS = ("new_max_pass_count", "new_pass_count_source")
REDUCER_COLUMNS = ("new_reducer_regions", "new_reducer_infeasible_stops",
                   "new_reducer_work", "new_reducer_out_of_fuel")
SLICE_HEADER = re.compile(
    r"([1-9][0-9]*)/([1-9][0-9]*) of ([0-9]+) fixtures, names_sha256 ([0-9a-f]{64})")
SLICE_OWN_HEADERS = frozenset(
    {"date", "box", "machine", "tally_slice", "compiler_source", "timeout_reruns", "undecided"})
SLICE_BOX_HEADERS = frozenset({"compiler_sha256", "ocaml", "z3"})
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
    "outcome",
    "checker_verdict",
    "rejection_kind",
    "target_match",
    "signature_sha256",
    "exact_signature_sha256",
    "unchecked_signature_sha256",
    "unchecked_exact_signature_sha256",
    "detail",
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
    "old_exact_signature_sha256",
    "old_unchecked_signature_sha256",
    "old_unchecked_exact_signature_sha256",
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
    "new_exact_signature_sha256",
    "new_unchecked_signature_sha256",
    "new_unchecked_exact_signature_sha256",
    "new_detail",
    "new_suite_max_pass_count",
    "new_suite_max_pass_case",
    "new_suite_max_pass_budget",
    "new_suite_pass_headroom",
    "reference_target",
    "reference_sha256",
    "flags",
    "fixture_sha256",
)


def suite_revision():
    # Dune can launch the writer under _build/default/src. Check the source
    # checkout even when the Python modules there are sandbox copies.
    root = os.fsdecode(subprocess.check_output(
        ["git", "rev-parse", "--show-toplevel"], cwd=ev.ROOT,
    ).removesuffix(b"\n"))
    revision = resolve_git_commit("HEAD", repo_root=root)
    if subprocess.check_output([
        "git", "status", "--porcelain", "--untracked-files=normal", "--",
        "src", "examples", "bench/floor",
        "bench/programs.tsv", "bench/auto_settings.tsv", "dune", "dune-project",
    ], cwd=root):
        raise ValueError("suite pass counts require clean compiler, test and fixture inputs")
    return revision


def init_suite_counts(compiler, build_digest, tests, timeout, selection, *argv):
    if ev.file_sha256(compiler) != build_digest:
        raise ValueError("Main.exe differs from the suite build; rebuild Tests.exe")
    header = (
        f"# suite-v1\tinvargent={suite_revision()}\tcompiler_sha256={build_digest}"
        f"\ttests_sha256={ev.file_sha256(tests)}\tcheck_timeout_ms={timeout}"
        f"\tslice={selection}\targv={json.dumps(argv)}\n"
    )
    path = os.environ["INVARGENT_PASS_COUNTS"]
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
    with os.fdopen(fd, "w", encoding="utf-8") as stream:
        stream.write(header)


def load_suite_pass_counts(paths, compiler, check_timeout, *, revision=None):
    """Keep, for each search and fixture, the record with the largest count.

    The kept record supplies its case and budget. Among records with equal
    counts, the smaller budget wins, then the case label that sorts first.
    """
    if not paths:
        return {}
    revision = revision or suite_revision()
    digest = ev.file_sha256(compiler)
    counts = {}
    for path in paths:
        with open(path, encoding="utf-8") as records:
            first = records.readline()
            if LEGACY_SUITE_PASS_RECORD.fullmatch(first):
                raise ValueError(f"{path}:1: fixture pass count lacks its case and budget")
            header = SUITE_HEADER.fullmatch(first)
            if not header:
                raise ValueError(f"{path}: missing or invalid suite-v1 provenance; regenerate counts")
            rev, sha, timeout, raw_args = header.groups()
            argv = json.loads(raw_args)
            if not isinstance(argv, list) or not all(isinstance(a, str) for a in argv):
                raise ValueError(f"{path}: invalid suite arguments")
            for key, got, expected in (
                ("revision", rev, revision), ("compiler_sha256", sha, digest),
                ("check_timeout_ms", timeout, str(check_timeout)),
            ):
                if got != expected:
                    raise ValueError(f"{path}: suite {key} mismatch: got {got}, expected {expected}")
            for lineno, line in enumerate(records, 2):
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


def names_digest(names):
    return hashlib.sha256("".join(name + "\n" for name in sorted(names)).encode()).hexdigest()


def slice_fixtures(part, *selections):
    """Return each selection's share of slice `part`, with its header lines.

    The slice is taken from the names of all selections together. Without a
    `part`, each selection is returned whole.
    """
    if part is None:
        return [(selection, []) for selection in selections]
    k, n = part
    names = sorted({f["program"] for selection in selections for f in selection})
    # Refuse in every slice: with fewer names, only the last slices would be empty.
    if n > len(names):
        raise ValueError(f"--slice {k}/{n}: {len(names)} fixtures are too few for {n} slices")
    share = set(names[k - 1::n])
    return [
        ([f for f in selection if f["program"] in share],
         [f"tally_slice: {k}/{n} of {len(selection)} fixtures, "
          f"names_sha256 {names_digest(f['program'] for f in selection)}"])
        for selection in selections
    ]


def read_slice(path):
    """Read one CSV of a `--slice` run: its slice, the whole it is of, header, columns, names."""
    header, fields, rows = ev.read_csv_with_header(path, strict=True)
    meta = {}
    for line in header:
        key, _, value = line.partition(":")
        if key in meta:
            raise ValueError(f"duplicate header line {key!r}")
        meta[key] = value.strip()
    if "tally_slice" not in meta:
        raise ValueError("no tally_slice header line: not a slice of a parity run")
    match = SLICE_HEADER.fullmatch(meta["tally_slice"])
    if match is None or int(match[1]) > int(match[2]):
        raise ValueError(f"malformed tally_slice header line: {meta['tally_slice']!r}")
    if "program" not in fields or any(None in row or None in row.values() for row in rows):
        raise ValueError("malformed CSV row, or no program column")
    whole = int(match[2]), int(match[3]), match[4]
    return SimpleNamespace(path=path, k=int(match[1]), whole=whole, meta=meta, fields=fields,
                           names=[row["program"] for row in rows])


def slice_problems(runs):
    """Say why `runs` are not the slices of one run, and what differs between their boxes."""
    problems, notes = [], []

    def values(key):
        return " and ".join(sorted({repr(run.meta.get(key)) for run in runs}))

    keys = {key for run in runs for key in run.meta} - SLICE_OWN_HEADERS
    differing = {key for key in keys if len({run.meta.get(key) for run in runs}) > 1}
    # Without a build of a clean revision, only the digest identifies the compiler.
    built = all(re.fullmatch(r"[0-9a-f]{40}", run.meta.get("invargent", ""))
                and run.meta.get("compiler_source") == "built" for run in runs)
    for key in sorted(differing):
        if key in SLICE_BOX_HEADERS and (built or key != "compiler_sha256"):
            notes.append(f"{key} differs: {values(key)}")
        else:
            problems.append(f"{key} differs: {values(key)}")
    if any(run.fields != runs[0].fields for run in runs):
        problems.append("the columns differ")
    if any(run.whole != runs[0].whole for run in runs):
        return problems + [f"slices of different wholes: {values('tally_slice')}"], notes

    n, count, digest = runs[0].whole
    given = collections.Counter(run.k for run in runs)
    missing = [f"{k}/{n}" for k in range(1, n + 1) if k not in given]
    doubled = [f"{k}/{n}" for k in sorted(given) if given[k] > 1]
    if missing:
        problems.append("missing: slice " + ", ".join(missing))
    if doubled:
        problems.append("given more than once: slice " + ", ".join(doubled))
    if missing or doubled:
        return problems, notes
    names = collections.Counter(name for run in runs for name in run.names)
    repeated = sorted(name for name, times in names.items() if times > 1)
    if repeated:
        problems.append("more than one row for " + ", ".join(repeated))
    if len(names) != count or names_digest(names) != digest:
        problems.append(f"the rows name {len(names)} fixtures, "
                        f"which are not the {count} that the headers count")
    return problems, notes


def check_slices(argv):
    parser = argparse.ArgumentParser(prog="parity_tally.py check-slices", description=(
        "Check that CSVs of --slice runs are together one whole run. Give the CSVs of one "
        "side: check base.csv files and head.csv files separately."
    ))
    parser.add_argument("csvs", nargs="+", metavar="CSV")
    args = parser.parse_args(argv)
    runs, problems, notes = [], [], []
    for path in args.csvs:
        try:
            runs.append(read_slice(path))
        except (OSError, ValueError, csv.Error) as e:
            problems.append(f"{path}: {e}")
    if not problems:
        problems, notes = slice_problems(runs)
    for note in notes:
        print(f"note: {note}")
    for problem in problems:
        print(f"error: {problem}", file=sys.stderr)
    if problems:
        return 1
    n, count, _ = runs[0].whole
    print(f"Complete: {n} slices with the {count} fixtures of scope "
          f"{runs[0].meta.get('scope')} at {runs[0].meta.get('invargent')}")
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


def read_fixture_listing(check_flags_exe=None, registry_path=None, manifest_path=None):
    """Return parsed fixture rows and the digest of the listing that supplied them."""
    if check_flags_exe is None:
        check_flags_exe = CHECK_FLAGS_EXE
    if registry_path is None:
        registry_path = FIXTURE_REGISTRY
    if manifest_path is None:
        manifest_path = MANIFEST_PATH
    if not os.path.exists(check_flags_exe):
        raise FileNotFoundError(
            f"{check_flags_exe} is missing; build it with `dune build src/CheckProgramFlags.exe`"
        )
    proc = subprocess.run(
        [check_flags_exe, "--list", registry_path, manifest_path],
        cwd=ev.ROOT,
        capture_output=True,
        timeout=30,
    )
    stdout = ev.decode_output(proc.stdout)
    stderr = ev.decode_output(proc.stderr)
    if proc.returncode != 0:
        msg = (stderr or stdout).strip()
        raise RuntimeError(f"CheckProgramFlags --list failed (exit {proc.returncode}): {msg}")
    return parse_fixture_listing(stdout), hashlib.sha256(proc.stdout).hexdigest()


def load_fixtures(check_flags_exe=None, suite_path=None, manifest_path=None):
    """Return parsed fixture rows from the registry or an archived suite source."""
    rows, _ = read_fixture_listing(check_flags_exe, suite_path, manifest_path)
    return rows


def fixture_listing_header(registry, digest):
    return [f"fixture_registry: {registry}", f"fixture_listing_sha256: {digest}"]


def load_all_example_fixtures(fixtures, *, examples_dir=None):
    """Union `CheckProgramFlags` fixtures with every `examples/*.gadt` file.

    Listed fixtures keep their suite/manifest status, flags, `expected_rejection`,
    and `must_decide` from `CheckProgramFlags`. Unlisted `examples/*.gadt` files
    get default empty flags (`in_suite="none"`, `in_manifest="0"`).
    """
    if examples_dir is None:
        examples_dir = ev.EXAMPLES
    by_name = {row["program"]: row for row in fixtures}
    for entry in sorted(os.listdir(examples_dir)):
        if not entry.endswith(".gadt"):
            continue
        full = os.path.join(examples_dir, entry)
        if not os.path.isfile(full):
            continue
        name = entry[:-len(".gadt")]
        if not name or name != name.strip() or any(ch in name for ch in "\t\r\n"):
            raise ValueError(f"invalid example filename under {examples_dir}: {entry!r}")
        if name not in by_name:
            by_name[name] = {
                "program": name,
                "in_suite": "none",
                "in_manifest": "0",
                "flags": "",
                "expected_rejection": "",
                "must_decide": "0",
            }
    return [by_name[name] for name in sorted(by_name)]


def select_fixtures(fixtures, *, scope="all", programs=None, examples_dir=None):
    """Filter fixtures by scope (`all`, `suite`, `manifest`, `examples`) and optional names."""
    if scope == "all":
        scoped = list(fixtures)
    elif scope == "suite":
        scoped = [f for f in fixtures if f["in_suite"] == "active"]
    elif scope == "manifest":
        scoped = [f for f in fixtures if f["in_manifest"] == "1"]
    elif scope == "examples":
        scoped = load_all_example_fixtures(fixtures, examples_dir=examples_dir)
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


def parse_flags(text):
    """Map each option in a flag string to its value, or None for a bare option.

    >>> parse_flags("-full_annot -affine_penalty -1")
    {'-full_annot': None, '-affine_penalty': '-1'}
    """
    flags = {}
    name = None
    for token in text.split():
        if FLAG_NAME.fullmatch(token):
            if token in flags:
                raise ValueError(f"repeated option {token} in {text!r}")
            name = token
            flags[name] = None
        elif name is None or flags[name] is not None:
            raise ValueError(f"expected an option name, got {token!r} in {text!r}")
        else:
            flags[name] = token
    return flags


def format_flags(flags):
    return " ".join(name if value is None else f"{name} {value}"
                    for name, value in flags.items())


def parse_flag_overrides(add_flags, drop_flags):
    """Validate the override options without consulting a compiler or listing."""
    def collect(option, values):
        collected = {}
        for text in values:
            try:
                flags = parse_flags(text)
            except ValueError as e:
                raise ValueError(f"{option}: {e}") from None
            if len(flags) != 1:
                raise ValueError(f"{option}: expected one compiler option, got {text!r}")
            if flags.keys() & collected.keys():
                raise ValueError(f"{option}: {next(iter(flags))} given twice")
            collected.update(flags)
        return collected

    add = collect("--add-flag", add_flags)
    drop = collect("--drop-flag", drop_flags)
    for name, value in drop.items():
        if value is not None:
            raise ValueError(f"--drop-flag: give {name} without a value; its value is dropped too")
        if name in add and add[name] is None:
            raise ValueError(f"{name} is both dropped and added")
    for name in add:
        if name in RESERVED_FLAGS:
            raise ValueError(f"--add-flag: {name} is reserved: {RESERVED_FLAGS[name]}")
    return SimpleNamespace(add=add, drop=drop)


def flag_overrides_header(overrides):
    return [f"{key}: {format_flags(flags)}"
            for key, flags in (("drop_flags", overrides.drop), ("add_flags", overrides.add))
            if flags]


def apply_flag_overrides(overrides, *selections):
    """Return copies of the fixture selections with the overrides in their flags.

    A dropped option must occur in at least one selection, so that a comparison
    can drop an option that only one side's listing still has.
    """
    if not overrides.add and not overrides.drop:
        return selections
    dropped = set()
    conflicts = {}
    changed = []
    for selection in selections:
        rows = []
        for fixture in selection:
            try:
                flags = parse_flags(fixture["flags"])
            except ValueError as e:
                raise ValueError(f"{fixture['program']}: {e}") from None
            dropped |= flags.keys() & overrides.drop.keys()
            flags = {name: value for name, value in flags.items() if name not in overrides.drop}
            for name, value in overrides.add.items():
                if flags.setdefault(name, value) != value:
                    conflicts.setdefault(name, {})[fixture["program"]] = flags[name]
            rows.append(dict(fixture, flags=format_flags(flags)))
        changed.append(rows)
    absent = [name for name in overrides.drop if name not in dropped]
    if absent:
        raise ValueError(f"--drop-flag: no selected fixture has {', '.join(absent)}")
    if conflicts:
        raise ValueError("; ".join(
            f"--add-flag: {name} has another value in "
            + ", ".join(f"{program} ({value})" for program, value in found.items())
            + f"; add --drop-flag={name} to replace it"
            for name, found in conflicts.items()
        ))
    return tuple(changed)


def check_added_flags(compiler, overrides):
    """Refuse an added option unless `compiler` accepts it as written.

    `-help` ends OCaml's option parsing with exit 0. After a bare option it is
    reached. After an option that takes a value it is consumed as that value.
    """
    def probe(*argv):
        with tempfile.TemporaryDirectory(prefix="invargent-parity-probe-") as work:
            status, out, err, _ = ev.run_split([compiler, *argv, "-help"], 10, cwd=work)
        if status is None:
            raise RuntimeError(f"compiler timed out on {' '.join(argv)} -help: {compiler}")
        lines = ev.join_output(out, err).strip().splitlines()
        return status, lines[0][:160] if lines else f"exit {status}"

    for name, value in overrides.add.items():
        status, detail = probe(name)
        if value is None:
            if status != 0:
                raise RuntimeError(
                    f"--add-flag: {compiler} does not accept {name} without a value: {detail}")
            continue
        if status == 0:
            raise RuntimeError(f"--add-flag: {name} takes no value in {compiler}")
        status, detail = probe(name, value)
        if status != 0:
            raise RuntimeError(f"--add-flag: {compiler} does not accept {name} {value}: {detail}")


def join_override_values(argv):
    """Write `--add-flag -x` as `--add-flag=-x`, since argparse reads `-x` as an option."""
    joined = []
    for arg in argv:
        if (joined and joined[-1] in ("--add-flag", "--drop-flag")
                and arg.startswith("-") and not arg.startswith("--")):
            joined[-1] += "=" + arg
        else:
            joined.append(arg)
    return joined


def classify_run(status, out, signature, flags, target_text, err="", *,
                 raw_signature=None):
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
        "exact_signature_sha256": "",
        "unchecked_signature_sha256": "",
        "unchecked_exact_signature_sha256": "",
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
        sig_bytes = raw_signature if raw_signature is not None else signature.encode("utf-8")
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
        base["exact_signature_sha256"] = hashlib.sha256(sig_bytes).hexdigest()
        return base

    option_error = ev.cli_option_error(out, err)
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


def traced_pass_count(err, result):
    """Mirror Trace.with_max_pass_count across attempts, including failed ones."""
    if result["outcome"] in ("timeout", "killed", "error"):
        return "", "unavailable"
    highest = 0
    for line in err.splitlines():
        if line.startswith("TRACE pass "):
            match = TRACE_PASS.fullmatch(line)
            if match is None:
                return "", "unavailable"
            highest = max(highest, int(match[1]))
    if highest:
        return highest, "cli"
    if result["rejection_kind"] in ("parse_error", "value_restriction"):
        return "", "refused_before_search"
    return "", "unavailable"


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
        if os.path.exists(gadti_path):
            with open(gadti_path, "rb") as f:
                raw_signature = f.read()
            signature = raw_signature.decode("utf-8")
        else:
            raw_signature = None
            signature = None
    # Trace timings would otherwise replace the last rejection diagnostic.
    diagnostics = err
    if "-trace" in extra_flags:
        diagnostics = "".join(line for line in err.splitlines(keepends=True)
                              if not line.startswith("TRACE "))
    reducer_counts = ("",) * len(REDUCER_COLUMNS)
    if "-reducer_counts" in flags:
        kept = []
        for line in diagnostics.splitlines(keepends=True):
            report = REDUCER_REPORT.fullmatch(line.rstrip("\n"))
            if report:
                reducer_counts = report.groups()
            else:
                kept.append(line)
        diagnostics = "".join(kept)
    result = classify_run(
        status, out, signature, list(flags) + list(extra_flags), target_text,
        err=diagnostics, raw_signature=raw_signature,
    )
    if "-trace" in extra_flags:
        result["pass_count"] = traced_pass_count(err, result)
    result["reducer_counts"] = reducer_counts
    return result


def timed_out_run(row):
    """Which run of the row's fixture timed out: "checked", "unchecked" or neither ("")."""
    if row["new_outcome"] == "timeout":
        return "checked"
    if row["new_target_match"] == "no answer: timeout":
        return "unchecked"
    return ""


def timeout_columns(row):
    """The columns that a timed-out run left without an answer."""
    run = timed_out_run(row)
    if not run:
        return frozenset()
    columns = {"reference_target", "reference_sha256"}
    if run == "unchecked":
        return columns | {"new_target_match", "new_unchecked_signature_sha256",
                          "new_unchecked_exact_signature_sha256"}
    columns |= {"outcome"} | {f"new_{field}" for field in RESULT_FIELDS}
    # A count from the suite does not depend on this run.
    if row.get("new_pass_count_source") == "unavailable":
        columns.update(PASS_COLUMNS)
    return columns.union(REDUCER_COLUMNS)


def unchecked_rerun(compiler, name, raw_bytes, flags, check_timeout, infer_timeout,
                    target_text):
    """Compare a refuted fixture's unchecked signature with its target and hash it.

    Returns `(target_match, normalized_sha256, exact_sha256, error, accepted)`.
    When the `-no_check` run does not accept, `target_match` is
    `no answer: <outcome>` and the signature hashes are blank.
    """
    res = run_single(
        compiler, name, raw_bytes, flags, check_timeout, infer_timeout,
        ["-no_check"], target_text,
    )
    error = (res["detail"] or "tool error") if res["outcome"] == "error" else None
    if res["outcome"] != "accepts":
        return "no answer: " + res["outcome"], "", "", error, False
    return (
        res["target_match"],
        res["signature_sha256"],
        res["exact_signature_sha256"],
        error,
        True,
    )


def run_fixture_pair(fixture, *, compiler, infer_timeout, check_timeout, examples_dir=None,
                     trace_passes=False):
    """Run the compiler on one fixture and build its CSV row dict."""
    if examples_dir is None:
        examples_dir = ev.EXAMPLES
    name = fixture["program"]
    gadt_path = os.path.join(examples_dir, name + ".gadt")
    with open(gadt_path, "rb") as f:
        raw_bytes = f.read()
    fhash = hashlib.sha256(raw_bytes).hexdigest()
    target_path = os.path.join(examples_dir, name + ".gadti.target")
    if os.path.exists(target_path):
        with open(target_path, "rb") as f:
            target_bytes = f.read()
        target_text = target_bytes.decode("utf-8")
        target_name = os.path.basename(target_path)
        target_digest = hashlib.sha256(target_bytes).hexdigest()
    else:
        target_bytes = None
        target_text = None
        target_name = ""
        target_digest = ""
    flags_str = fixture["flags"]
    flags = flags_str.split() if flags_str else []
    eff_check_timeout = 0 if fixture["must_decide"] == "1" else check_timeout

    rerun_error = False
    used_target = False
    res = run_single(
        compiler, name, raw_bytes, flags, eff_check_timeout, infer_timeout,
        ("-trace",) if trace_passes else (), target_text,
    )
    if res["outcome"] == "accepts" and target_bytes is not None:
        used_target = True
    if fixture["expected_rejection"] and res["outcome"] == "checker_refuted":
        (
            res["target_match"],
            res["unchecked_signature_sha256"],
            res["unchecked_exact_signature_sha256"],
            error,
            unchecked_accepted,
        ) = unchecked_rerun(
            compiler, name, raw_bytes, flags, eff_check_timeout, infer_timeout,
            target_text,
        )
        if unchecked_accepted and target_bytes is not None:
            used_target = True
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
        "reference_target": target_name if used_target else "",
        "reference_sha256": target_digest if used_target else "",
        "flags": flags_str,
        "fixture_sha256": fhash,
    }
    for field in RESULT_FIELDS:
        row[f"old_{field}"] = ""
        row[f"new_{field}"] = res[field]
    if trace_passes:
        row["new_max_pass_count"], row["new_pass_count_source"] = res["pass_count"]
    if "-reducer_counts" in flags:
        row.update(zip(REDUCER_COLUMNS, res["reducer_counts"]))
    return row


def format_summary(rows, *, scope="all"):
    """Format human-readable corpus tally counts for stdout."""
    counts = collections.Counter(r["outcome"] for r in rows)
    suite_counts = collections.Counter(r["in_suite"] for r in rows)
    manifest_only = [r for r in rows if r["in_suite"] == "none" and r["in_manifest"] == "1"]
    unlisted = [r for r in rows if r["in_suite"] == "none" and r["in_manifest"] == "0"]
    lines = []
    parts = [f"{len(rows)} fixtures"]
    if scope == "all":
        parts.append(
            f"active={suite_counts['active']}, todo={suite_counts['todo']}, "
            f"manifest_only={len(manifest_only)}"
        )
    elif scope == "examples":
        parts.append(
            f"active={suite_counts['active']}, todo={suite_counts['todo']}, "
            f"manifest_only={len(manifest_only)}, unlisted={len(unlisted)}"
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

    if scope in ("all", "examples"):
        subsets = [
            ("active suite", [r for r in rows if r["in_suite"] == "active"]),
            ("todo", [r for r in rows if r["in_suite"] == "todo"]),
            ("manifest_only", manifest_only),
        ]
        if scope == "examples":
            subsets.append(("unlisted", unlisted))
        subsets.append(("manifest (programs.tsv)", [r for r in rows if r["in_manifest"] == "1"]))
        lines.append("By subset:")
        for label, sub in subsets:
            if not sub:
                continue
            sc = collections.Counter(r["outcome"] for r in sub)
            detail = ", ".join(f"{cls}={sc[cls]}" for cls in sorted(sc))
            lines.append(f"  {label} ({len(sub)}): {detail}")

    return "\n".join(lines)


def write_csv(path, rows, header_lines, *, cli_pass_counts=False, reducer_counts=False):
    # Keep `path` unnormalized so `os.makedirs` follows symlinks before `..`
    # in the same traversal order as `open()` and `evaluate._repo_relpath()`.
    parent = os.path.dirname(path)
    if parent:
        os.makedirs(parent, exist_ok=True)
    with open(path, "w", encoding="utf-8", newline="") as f:
        for line in header_lines:
            f.write("# " + line + "\n")
        columns = CSV_COLUMNS + PASS_COLUMNS if cli_pass_counts else CSV_COLUMNS
        if reducer_counts:
            columns += REDUCER_COLUMNS
        w = csv.DictWriter(f, fieldnames=columns)
        w.writeheader()
        for row in rows:
            w.writerow(row)


def compiler_source_header(built):
    """Say whether this tally built the compiler, or was given one whose source it cannot know."""
    return "compiler_source: " + ("built" if built else "unverified")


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
                             *, examples_dir=None, extra_inputs=()):
    """Return the tally input or protected tree aliased by `out_path`, or None."""
    if examples_dir is None:
        examples_dir = ev.EXAMPLES
    inputs = list(suite_pass_counts) + list(extra_inputs)
    for fixture in selected:
        name = fixture["program"]
        inputs.append(os.path.join(examples_dir, name + ".gadt"))
        inputs.append(os.path.join(examples_dir, name + ".gadti.target"))
    inputs.extend([
        FIXTURE_REGISTRY,
        os.path.join(ev.ROOT, "bench", "programs.tsv"),
        os.path.join(ev.ROOT, "bench", "auto_settings.tsv"),
        os.path.join(ev.ROOT, "dune"),
        os.path.join(ev.ROOT, "dune-project"),
        CHECK_FLAGS_EXE,
        compiler,
        os.path.abspath(__file__),
        os.path.abspath(ev.__file__),
        os.path.join(BENCH_DIR, "compare.py"),
    ])
    return ev.find_output_collision(
        out_path,
        inputs=inputs,
        protected_dirs=(examples_dir, os.path.join(ev.ROOT, "src")),
    )


def resolve_git_commit(rev, *, repo_root=None):
    """Resolve `rev` to a 40-hex commit SHA in `repo_root`."""
    if repo_root is None:
        repo_root = ev.ROOT
    proc = subprocess.run(
        ["git", "rev-parse", "--verify", f"{rev}^{{commit}}"],
        cwd=repo_root,
        capture_output=True,
    )
    if proc.returncode != 0:
        detail = ev.decode_output(proc.stderr or proc.stdout).strip()
        raise RuntimeError(f"cannot resolve git revision {rev!r}: {detail}")
    return ev.decode_output(proc.stdout).strip()


def extract_git_revision(commit_sha, dest_dir, *, repo_root=None):
    """Extract `commit_sha` via `git archive` into `dest_dir`."""
    if repo_root is None:
        repo_root = ev.ROOT
    proc = subprocess.run(
        ["git", "archive", "--format=tar", commit_sha],
        cwd=repo_root,
        capture_output=True,
    )
    if proc.returncode != 0:
        detail = ev.decode_output(proc.stderr or proc.stdout).strip()
        raise RuntimeError(f"git archive failed for {commit_sha}: {detail}")
    with tarfile.open(fileobj=io.BytesIO(proc.stdout), mode="r:") as archive:
        if hasattr(tarfile, "data_filter"):
            archive.extractall(dest_dir, filter="data")
        else:
            archive.extractall(dest_dir)


def build_base_tree(base_src):
    """Build `src/Main.exe` and `src/CheckProgramFlags.exe` in an extracted base tree."""
    build_dir = os.path.join(base_src, "_build")
    proc = subprocess.run(
        [
            "dune", "build",
            "--root", base_src,
            "--build-dir", build_dir,
            "src/CheckProgramFlags.exe",
            "src/Main.exe",
        ],
        cwd=base_src,
        capture_output=True,
    )
    if proc.returncode != 0:
        detail = ev.decode_output(proc.stderr or proc.stdout).strip()
        tail = "\n".join(detail.splitlines()[-10:]) if detail else f"exit {proc.returncode}"
        raise RuntimeError(f"dune build failed for base revision: {tail}")
    return (
        os.path.join(build_dir, "default", "src", "Main.exe"),
        os.path.join(build_dir, "default", "src", "CheckProgramFlags.exe"),
    )


def run_tally(selected, *, compiler, infer_timeout, check_timeout, jobs,
              examples_dir=None, pass_counts=None, cli_pass_counts=False):
    """Execute the compiler on `selected` fixtures and return ordered CSV rows."""
    if pass_counts is None:
        pass_counts = {}
    results = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        futures = {
            pool.submit(
                run_fixture_pair,
                f,
                compiler=compiler,
                infer_timeout=infer_timeout,
                check_timeout=check_timeout,
                examples_dir=examples_dir,
                trace_passes=cli_pass_counts and ("new", f["program"]) not in pass_counts,
            ): f["program"]
            for f in selected
        }
        for fut in concurrent.futures.as_completed(futures):
            name = futures[fut]
            results[name] = fut.result()
    ordered = [results[f["program"]] for f in selected]
    for row in ordered:
        for column, value in suite_pass_cells(None).items():
            row[f"old_suite_{column}"] = value
        entry = pass_counts.get(("new", row["program"]))
        if cli_pass_counts and entry is not None:
            row["new_max_pass_count"] = entry.count
            row["new_pass_count_source"] = "suite"
        for column, value in suite_pass_cells(entry).items():
            row[f"new_suite_{column}"] = value
    return ordered


def rerun_one_sided_timeouts(base_rows, head_rows, run_base, run_head, infer_timeout):
    """Run each pair again, with a longer limit, where a run timed out on one side only.

    `run_base` and `run_head` take the names of the fixtures to run and the limit.
    Returns both row lists with the new rows in place, and the header lines
    that record the reruns.
    """
    base = {r["program"]: r for r in base_rows}
    head = {r["program"]: r for r in head_rows}

    def timeouts(name):
        """The timed-out run of each side, where a timeout hides the comparison's answer."""
        runs = timed_out_run(base[name]), timed_out_run(head[name])
        checked = base[name]["outcome"], head[name]["outcome"]
        answers = {*checked, base[name]["new_target_match"], head[name]["new_target_match"]}
        if answers & {"tool_error", "killed", "no answer: killed"}:
            return "", ""
        if "checked" not in runs and checked[0] != checked[1]:
            return "", ""
        return runs

    def outcomes(name):
        return " -> ".join(
            row["outcome"] + (" (-no_check timeout)" if timed_out_run(row) == "unchecked" else "")
            for row in (base[name], head[name]))

    names = [name for name in base if name in head and len(set(timeouts(name))) == 2]
    if not names:
        return base_rows, head_rows, []
    limit = RERUN_FACTOR * infer_timeout
    print(f"Rerunning at {limit} s per run, after a timeout on one side: {', '.join(names)}",
          file=sys.stderr)
    first = {name: outcomes(name) for name in names}
    for rows, run in ((base, run_base), (head, run_head)):
        rows.update((r["program"], r) for r in run(names, limit))
    for name in names:
        print(f"Reran {name} at {limit} s per run: {first[name]}, then {outcomes(name)}")
    # JSON, because a fixture's name can hold any separator.
    header = [f"timeout_reruns: {limit} s per run: {json.dumps(names)}"]
    undecided = [name for name in names if any(timeouts(name))]
    if undecided:
        header.append(f"undecided: {json.dumps(undecided)}")
    return list(base.values()), list(head.values()), header


def report_pass_counts(label, rows):
    sources = collections.Counter(r["new_pass_count_source"] for r in rows)
    print(f"{label} pass counts: " + ", ".join(
        f"{key}={sources[key]}" for key in ("suite", "cli", "refused_before_search", "unavailable")
    ))


def _check_missing_examples(selected, examples_dir):
    missing = [
        f["program"] for f in selected
        if not os.path.exists(os.path.join(examples_dir, f["program"] + ".gadt"))
    ]
    if missing:
        raise RuntimeError(
            f"missing fixture file(s) under {examples_dir}: {', '.join(missing)}"
        )


def _check_base_compiler_build_collision(base_compiler_path):
    """Refuse a `--base-compiler` path that `dune build` in the worktree could overwrite."""
    build_dir = os.path.join(ev.ROOT, "_build")
    real_base = os.path.realpath(base_compiler_path)
    real_build = os.path.realpath(build_dir)
    real_exe = os.path.realpath(ev.DEV_EXE)
    same_as_exe = False
    if os.path.exists(base_compiler_path) and os.path.exists(ev.DEV_EXE):
        try:
            same_as_exe = os.path.samefile(base_compiler_path, ev.DEV_EXE)
        except OSError:
            same_as_exe = False
    if (
        same_as_exe
        or real_base == real_exe
        or real_base == real_build
        or real_base.startswith(real_build + os.sep)
    ):
        return (
            f"--base-compiler {base_compiler_path} lies inside or aliases the "
            f"worktree build output ({ev.DEV_EXE}); copy the baseline binary outside "
            f"_build/ or pass --no-build"
        )
    return None


def _check_compare_output_pair(out_dir, selected, head_compiler, *, extra_inputs=()):
    """Verify `base.csv` and `head.csv` under `out_dir` neither alias inputs nor each other."""
    out_base = os.path.join(out_dir, "base.csv")
    out_head = os.path.join(out_dir, "head.csv")
    for candidate in (out_base, out_head):
        if os.path.islink(candidate):
            return f"--out {out_dir}: refusing symlink destination {candidate}"
    if os.path.realpath(out_base) == os.path.realpath(out_head):
        return f"--out {out_dir}: base.csv and head.csv resolve to the same destination"
    for candidate, other in ((out_base, out_head), (out_head, out_base)):
        collision = find_out_input_collision(
            candidate, selected, (), head_compiler,
            extra_inputs=tuple(extra_inputs) + (other,),
        )
        if collision is not None:
            return f"--out {out_dir} ({candidate}) aliases {collision}"
    return None


def _run_compare_mode(args, head_compiler, head_scoped, head_listing_header, overrides):
    """Run baseline and head tallies, write `base.csv` and `head.csv`, and compare."""
    base_compiler_arg = args.base_compiler
    if base_compiler_arg is not None:
        if not os.path.exists(base_compiler_arg):
            print(f"error: base compiler executable not found: {base_compiler_arg}",
                  file=sys.stderr)
            return 1
        try:
            check_single_search_compiler(base_compiler_arg)
            check_added_flags(base_compiler_arg, overrides)
        except (OSError, RuntimeError) as e:
            print(f"error: {e}", file=sys.stderr)
            return 1

    base_sha = None
    if args.compare_base is not None:
        try:
            base_sha = resolve_git_commit(args.compare_base)
        except (OSError, RuntimeError) as e:
            print(f"error: {e}", file=sys.stderr)
            return 1

    extra_inputs = (base_compiler_arg,) if base_compiler_arg else ()
    extra_inputs += tuple(args.base_suite_pass_counts + args.suite_pass_counts)
    if args.out:
        out_err = _check_compare_output_pair(
            args.out, head_scoped, head_compiler, extra_inputs=extra_inputs,
        )
        if out_err is not None:
            print(f"error: {out_err}", file=sys.stderr)
            return 1

    with tempfile.TemporaryDirectory(prefix="invargent-compare-base-") as tmp_dir:
        out_dir = args.out if args.out else os.path.join(tmp_dir, "csv")
        base_csv = os.path.join(out_dir, "base.csv")
        head_csv = os.path.join(out_dir, "head.csv")
        exclude_paths = (base_csv, head_csv) if args.out else ()

        if base_sha is not None:
            base_src = os.path.join(tmp_dir, "base-src")
            os.makedirs(base_src)
            try:
                extract_git_revision(base_sha, base_src)
                base_compiler, base_check_flags = build_base_tree(base_src)
                if not os.path.exists(base_compiler):
                    raise RuntimeError(f"base compiler executable not found: {base_compiler}")
                check_single_search_compiler(base_compiler)
                check_added_flags(base_compiler, overrides)
                base_examples = os.path.join(base_src, "examples")
                base_registry = FIXTURE_REGISTRY_PATH
                if not os.path.exists(os.path.join(base_src, base_registry)):
                    base_registry = os.path.join("src", "InvarGenTTest.ml")
                base_all, base_digest = read_fixture_listing(
                    check_flags_exe=base_check_flags,
                    registry_path=os.path.join(base_src, base_registry),
                    manifest_path=os.path.join(base_src, "bench", "programs.tsv"),
                )
                base_listing_header = fixture_listing_header(base_registry, base_digest)
                base_scoped = select_fixtures(
                    base_all, scope=args.scope, examples_dir=base_examples,
                )
                if args.programs:
                    base_by_name = {f["program"]: f for f in base_scoped}
                    head_by_name = {f["program"]: f for f in head_scoped}
                    unknown = [
                        p for p in args.programs
                        if p not in base_by_name and p not in head_by_name
                    ]
                    if unknown:
                        raise ValueError(
                            f"unknown fixture(s) for scope {args.scope!r}: {', '.join(unknown)}"
                        )
                    dedup = list(dict.fromkeys(args.programs))
                    base_selected = [base_by_name[p] for p in dedup if p in base_by_name]
                    head_selected = [head_by_name[p] for p in dedup if p in head_by_name]
                else:
                    base_selected = base_scoped
                    head_selected = head_scoped
                _check_missing_examples(base_selected, base_examples)
                _check_missing_examples(head_selected, ev.EXAMPLES)
            except (OSError, ValueError, RuntimeError) as e:
                print(f"error: {e}", file=sys.stderr)
                return 1
            base_revision = base_sha
        else:
            base_compiler = base_compiler_arg
            base_examples = ev.EXAMPLES
            base_selected = head_scoped
            head_selected = head_scoped
            base_revision = "unknown (external --base-compiler)"
            base_listing_header = head_listing_header

        try:
            base_selected, head_selected = apply_flag_overrides(
                overrides, base_selected, head_selected)
            (base_selected, base_slice), (head_selected, head_slice) = slice_fixtures(
                args.slice, base_selected, head_selected)
            base_counts = load_suite_pass_counts(
                args.base_suite_pass_counts, base_compiler, args.check_timeout, revision=base_sha,
            )
            head_counts = load_suite_pass_counts(
                args.suite_pass_counts, head_compiler, args.check_timeout,
            )
        except (OSError, ValueError, RuntimeError, subprocess.CalledProcessError) as e:
            print(f"error: {e}", file=sys.stderr)
            return 1

        run_header = [
            f"scope: {args.scope}",
            *flag_overrides_header(overrides),
            "search: new",
            limits_header(args.infer_timeout, args.check_timeout),
        ]
        base_tc = ev.toolchain(None, compiler=base_compiler, revision=base_revision,
                               exclude_paths=exclude_paths)
        base_header = base_tc + [compiler_source_header(base_sha is not None)]
        base_header += base_listing_header + base_slice + run_header

        head_revision = "unknown (external --compiler)" if args.compiler else None
        head_tc = ev.toolchain(None, compiler=head_compiler, revision=head_revision,
                               exclude_paths=exclude_paths)
        head_header = head_tc + [compiler_source_header(not (args.no_build or args.compiler))]
        head_header += head_listing_header + head_slice + run_header

        try:
            run_base = functools.partial(
                run_tally,
                compiler=base_compiler,
                check_timeout=args.check_timeout,
                jobs=args.jobs,
                examples_dir=base_examples,
                pass_counts=base_counts,
                cli_pass_counts=args.cli_pass_counts,
            )
            run_head = functools.partial(
                run_tally,
                compiler=head_compiler,
                check_timeout=args.check_timeout,
                jobs=args.jobs,
                examples_dir=ev.EXAMPLES,
                pass_counts=head_counts,
                cli_pass_counts=args.cli_pass_counts,
            )
            base_rows = run_base(base_selected, infer_timeout=args.infer_timeout)
            head_rows = run_head(head_selected, infer_timeout=args.infer_timeout)
            base_rows, head_rows, rerun_header = rerun_one_sided_timeouts(
                base_rows, head_rows,
                lambda names, limit: run_base(
                    [f for f in base_selected if f["program"] in names], infer_timeout=limit),
                lambda names, limit: run_head(
                    [f for f in head_selected if f["program"] in names], infer_timeout=limit),
                args.infer_timeout,
            )
            base_header += rerun_header
            head_header += rerun_header
            write_csv(base_csv, base_rows, base_header, cli_pass_counts=args.cli_pass_counts,
                      reducer_counts=args.reducer_counts)
            write_csv(head_csv, head_rows, head_header, cli_pass_counts=args.cli_pass_counts,
                      reducer_counts=args.reducer_counts)
        except OSError as e:
            print(f"error: {e}", file=sys.stderr)
            return 1

        if args.out:
            print(f"Wrote {base_csv}", file=sys.stderr)
            print(f"Wrote {head_csv}", file=sys.stderr)
        if args.cli_pass_counts:
            report_pass_counts("Base", base_rows)
            report_pass_counts("Head", head_rows)

        # Lazy import avoids circular import since compare.py imports parity_tally.
        import compare as cmp_mod  # noqa: E402
        cmp_rc = cmp_mod.main(["--fail-on-diff", base_csv, head_csv])

    base_errors = [r["program"] for r in base_rows if r["outcome"] == "tool_error"]
    head_errors = [r["program"] for r in head_rows if r["outcome"] == "tool_error"]
    if base_errors:
        print(
            f"error: tool error on base fixture(s): {', '.join(base_errors)}",
            file=sys.stderr,
        )
    if head_errors:
        print(
            f"error: tool error on head fixture(s): {', '.join(head_errors)}",
            file=sys.stderr,
        )
    if base_errors or head_errors:
        return 1
    return cmp_rc


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    if argv[:1] == ["--init-suite-counts"]:
        if len(argv) < 7 or not os.environ.get("INVARGENT_PASS_COUNTS"):
            sys.exit("--init-suite-counts is internal to Tests.exe")
        try:
            init_suite_counts(*argv[1:])
        except (OSError, ValueError, RuntimeError, subprocess.CalledProcessError) as e:
            print(f"error: {e}", file=sys.stderr)
            return 1
        return 0
    if argv[:1] == ["classify-suite"]:
        return classify_suite(argv[1:])
    if argv[:1] == ["check-slices"]:
        return check_slices(argv[1:])
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "programs",
        nargs="*",
        help="optional fixture names to run (within the chosen --scope)",
    )
    ap.add_argument(
        "--scope",
        choices=("all", "suite", "manifest", "examples"),
        default="all",
        help="fixture set to run: all (suite union manifest, default), "
             "suite (active InvarGenTTest fixtures), manifest (programs.tsv), "
             "or examples (every examples/*.gadt, keeping CheckProgramFlags flags)",
    )
    ap.add_argument(
        "--slice", type=ev.parse_slice, metavar="K/N",
        help="run the K-th of N slices that together cover the scope; "
             "`check-slices` checks that their CSVs are complete",
    )
    ap.add_argument(
        "--out",
        metavar="PATH",
        help="CSV file path in single-run mode, or output directory for base.csv "
             "and head.csv with --compare-base / --base-compiler",
    )
    ap.add_argument(
        "--suite-pass-counts",
        action="append",
        default=[],
        metavar="PATH",
        help="read suite pass counts for the worktree compiler (repeatable)",
    )
    ap.add_argument(
        "--base-suite-pass-counts", action="append", default=[], metavar="PATH",
        help="read suite pass counts for the baseline compiler (repeatable)",
    )
    ap.add_argument(
        "--cli-pass-counts", action="store_true",
        help="trace each checked CLI run without a suite count on its side",
    )
    ap.add_argument(
        "--compare-base",
        metavar="REV",
        help="extract and build git revision REV, run the selected scope on REV "
             "and the worktree, and fail if compare.py --fail-on-diff finds changes",
    )
    ap.add_argument(
        "--base-compiler",
        type=ev.compiler_path,
        metavar="PATH",
        help="compare a prebuilt baseline compiler against the worktree compiler "
             "(or --compiler) on the worktree's corpus with compare.py --fail-on-diff",
    )
    ap.add_argument(
        "--compiler",
        type=ev.compiler_path,
        help=f"path to invargent executable (default: {ev.DEV_EXE})",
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
    ap.add_argument(
        "--add-flag", action="append", default=[], metavar="FLAG",
        help="add one compiler option to every selected fixture's flags, quoted with "
             "its value if it takes one, as in '-iterations_timeout 24' (repeatable)",
    )
    ap.add_argument(
        "--drop-flag", action="append", default=[], metavar="NAME",
        help="drop the named compiler option and its value from every selected "
             "fixture's flags, before any --add-flag (repeatable)",
    )
    ap.add_argument(
        "--reducer-counts", action="store_true",
        help="run every selected fixture with -reducer_counts and record its report",
    )
    args = ap.parse_args(join_override_values(argv))
    try:
        overrides = parse_flag_overrides(args.add_flag, args.drop_flag)
    except ValueError as e:
        ap.error(str(e))
    if (overrides.add or overrides.drop) and (
            args.suite_pass_counts or args.base_suite_pass_counts):
        ap.error("--add-flag and --drop-flag cannot be combined with suite pass counts, "
                 "which come from runs without the overrides; use --cli-pass-counts alone")
    if args.reducer_counts:
        overrides.add["-reducer_counts"] = None
    if args.slice and args.programs:
        ap.error("--slice divides the whole scope and takes no fixture names")
    if args.jobs < 1:
        ap.error("--jobs must be at least 1")
    if args.infer_timeout < 1:
        ap.error("--infer-timeout must be at least 1")
    if args.check_timeout < 0:
        ap.error("--check-timeout must be non-negative")
    compare_mode = args.compare_base is not None or args.base_compiler is not None
    if args.compare_base is not None and args.base_compiler is not None:
        ap.error("--compare-base and --base-compiler are mutually exclusive")
    if args.base_suite_pass_counts and not compare_mode:
        ap.error("--base-suite-pass-counts requires --compare-base or --base-compiler")
    if compare_mode and not args.cli_pass_counts and (
            args.suite_pass_counts or args.base_suite_pass_counts):
        ap.error("--suite-pass-counts cannot be combined with comparison without --cli-pass-counts")
    if compare_mode:
        if args.out and (os.path.exists(args.out) or os.path.islink(args.out)) and not os.path.isdir(args.out):
            ap.error(f"--out must be a directory path in compare mode: {args.out}")
    else:
        if args.out and os.path.isdir(args.out):
            ap.error(f"--out must be a file path, not a directory: {args.out}")

    compiler = args.compiler or ev.DEV_EXE
    if args.base_compiler and not args.no_build and not args.compiler:
        build_err = _check_base_compiler_build_collision(args.base_compiler)
        if build_err is not None:
            print(f"error: {build_err}", file=sys.stderr)
            return 1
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
        all_fixtures, listing_digest = read_fixture_listing()
        listing_header = fixture_listing_header(FIXTURE_REGISTRY_PATH, listing_digest)
        if args.compare_base is not None:
            # Validate positional names against the union of base and head scopes
            # inside _run_compare_mode so added or removed fixtures compare as unpaired.
            selected = select_fixtures(all_fixtures, scope=args.scope)
        else:
            selected = select_fixtures(all_fixtures, scope=args.scope, programs=args.programs)
    except (OSError, ValueError, RuntimeError) as e:
        print(f"error: {e}", file=sys.stderr)
        return 1

    if args.compare_base is None:
        try:
            _check_missing_examples(selected, ev.EXAMPLES)
        except RuntimeError as e:
            print(f"error: {e}", file=sys.stderr)
            return 1

    if args.compiler or args.no_build:
        try:
            check_single_search_compiler(compiler)
        except (OSError, RuntimeError) as e:
            print(f"error: {e}", file=sys.stderr)
            return 1

    try:
        check_added_flags(compiler, overrides)
        if not compare_mode:
            selected, = apply_flag_overrides(overrides, selected)
            (selected, slice_header), = slice_fixtures(args.slice, selected)
    except (OSError, ValueError, RuntimeError) as e:
        print(f"error: {e}", file=sys.stderr)
        return 1

    if compare_mode:
        return _run_compare_mode(args, compiler, selected, listing_header, overrides)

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

    try:
        pass_counts = load_suite_pass_counts(args.suite_pass_counts, compiler, args.check_timeout)
    except (OSError, ValueError, RuntimeError, subprocess.CalledProcessError) as e:
        print(f"error: {e}", file=sys.stderr)
        return 1

    revision = "unknown (external --compiler)" if args.compiler else None
    exclude_paths = (args.out,) if args.out else ()
    tc = ev.toolchain(None, compiler=compiler, revision=revision,
                      exclude_paths=exclude_paths)
    header_lines = tc + listing_header + slice_header + [
        compiler_source_header(not (args.no_build or args.compiler)),
        f"scope: {args.scope}",
        *flag_overrides_header(overrides),
        "search: new",
        limits_header(args.infer_timeout, args.check_timeout),
    ]

    try:
        ordered = run_tally(
            selected,
            compiler=compiler,
            infer_timeout=args.infer_timeout,
            check_timeout=args.check_timeout,
            jobs=args.jobs,
            examples_dir=ev.EXAMPLES,
            pass_counts=pass_counts,
            cli_pass_counts=args.cli_pass_counts,
        )
    except OSError as e:
        print(f"error: failed running compiler: {e}", file=sys.stderr)
        return 1

    if args.out:
        try:
            write_csv(args.out, ordered, header_lines, cli_pass_counts=args.cli_pass_counts,
                      reducer_counts=args.reducer_counts)
        except OSError as e:
            print(f"error: failed writing {args.out}: {e}", file=sys.stderr)
            return 1

    print(format_summary(ordered, scope=args.scope))
    if args.cli_pass_counts:
        report_pass_counts("Fixture", ordered)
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

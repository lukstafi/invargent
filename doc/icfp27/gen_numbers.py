#!/usr/bin/env python3
"""Generate numbers.tex and tables.tex for the paper from the benchmark table.

In sec-eval.tex, Q3 describes the individual inferred bounds and the
export of liquid_fft_tests by hand.

The limits header of results.csv supplies the compiler and CHC solver
budgets. Each must appear once as a comma-space separated field of the
form "InvarGenT N s per program" or "each CHC solver N s" with unsigned
integer seconds. The Horn answer and model check budget is unused.

    python3 doc/icfp27/gen_numbers.py           # from the repository root
    dune build @paper                        # the same, then the PDF

Inputs under bench/results: results.csv, floor_division.csv, entry_any.csv, ablation.csv,
toolchain.txt, pre_witness.csv, witness_queries.csv, invariant_retries.csv, quantified_queries.csv,
default_search.csv, query_times.csv, checker_solvers.csv, round_trip.csv, cross_host.json,
the three CSVs in mutation/, and the four CSVs and manifest.tsv in search_faults/. The
invargent line of toolchain.txt must be a clean 40-digit commit, since the paper prints its first digits.
A CSV that has an invargent line must give one there too, so a table made with uncommitted changes,
a supplied compiler or --no-build is refused.
results.csv must have the verdict, time and model columns of each required solver. --results-dir relocates these
files. For a fresh evaluation without pre_witness.csv, witness_queries.csv, checker_solvers.csv, round_trip.csv,
cross_host.json, mutation/, or search_faults/, the corresponding historical data still come from
<root>/bench/results. The manifests stay in bench/{dsolve,liquidhaskell}.tsv.

The floor-division rerun reads the invargent revision, program, variant and
outcome from floor_division.csv. For this corpus, examples/*_exact.gadt names
the division callers. Each has an original and two generated variants.
The other whole programs have only an original. Edited variants named by
bench/floor/PROGRAM.FORM.EDIT.gadt count only towards the run total.
The generator checks the row keys and the control verdicts. It counts
``accepts`` on generated rows and refuses checker rejections on any floor
variant. It does not read source text, signatures or diagnostics. The FFT
export counts come from results.csv.

The checker comparison reads program, invargent and checker_verdict, plus
flags and fixture_sha256 for the formerly undecided programs. For the checker limit
it reads "checker N ms" or "checker -check_timeout N" with
milliseconds as written by the archive and evaluator. A compiler
failure has no checker verdict. Only the structured rejection_kind tells
where it failed. The invariant count reads one nonnegative retry count per
accepted program. The replay's results_sha256 covers every byte of results.csv,
including metadata. An absent or stale replay leaves the count open.

The quantifier count reads the invargent revision and programs headers of
quantified_queries.csv and all its columns. The table must have the revision of
results.csv and one row for each accepted program, with the same flags,
obligations and fixture_sha256. Any other table is refused. Without a table,
the counts stay open.

The same holds for two tables with other rows. default_search.csv has one row for
each program with -auto, and gives its outcome and rejection_kind without that
option. Its flags must be the others of results.csv, and its time limits the same.
The paper names the timeouts and says that the search fails on the others, so any
other outcome is refused. query_times.csv has one row for each of the two programs
with the longest checks, and query_ms has the median time of each query in ms. The
paper prints them beside the checker times of results.csv. So a table from another
machine or with another checker limit than results.csv is refused, and so is one with
other counts than quantified_queries.csv.

The comparison of two neighbouring versions of the checker reads the invargent,
before and programs headers of witness_queries.csv, and its outcomes and counts.
The two revisions must be those of WITNESS_REVISIONS, and the programs those of
pre_witness.csv, which has the same benchmark set.
A row must have counts for the versions that accept the program, and no others.
The paper says that no program lost its acceptance, so a table with one is refused.

FirstPrograms counts the programs of pre_witness.csv, which are those of the first
benchmark set. The paper says that none has left the set, so one without a row in
results.csv is refused.

The ``-verify`` round trip reads the invargent revision, limits and programs
headers of round_trip.csv and its program, tier, invargent, round_trip and
fixture_sha256 columns. A row must have every cell and a whole digest in the
last column, so a table cut inside its last row is refused. The programs header must equal the number of rows, so a selection or
a truncated table is refused. Accepted rows, and no others, must have
round_trip ``verified`` or a key of ROUND_TRIP_CLASSES. The paper has no words
for ``killed`` and ``other``, so it refuses both. The generator does not read
detail or either time.

The full table reads checker_time (seconds with three decimal places) and
obligations (an unsigned count) together on checked successes. Both cells
must be empty elsewhere. A legacy table with neither column leaves the
measurements pending. Horn queries and diagnostics supply neither number.

Programs with options fall into three counts. SteeredPrograms have a search
option we chose, AutoPrograms only -auto among the search options, and
OtherOptionPrograms only options in OTHER_OPTIONS. These count the whole
benchmark set. ClaimSteeredPrograms and ClaimAutoPrograms count the accepted
programs of the DSolve and GADT tiers, for C2. ClaimHints counts those with
an assertion. An option this script does not know counts as chosen. An -auto
row must be an acceptance with an attempt number, the settings that won and
the time of the failed attempts, and the ablation must have run it under
those settings.

The checker's cost reads checker_time and infer_time on accepted rows: the
two totals, the median check, and the two longest checks with their sum.
An accepted row without a checker time leaves all five macros open.

Use a trusted output directory. The generator creates missing TeX files
and truncates existing regular files. Plain open follows symlinks and
leaves FIFOs, devices, descriptor paths and other special files to the OS,
where opening them can block or fail.

Mutation counts use the plan digest, compiler hash and revision, plan keys
and explicit test counts, and the verdict and three stage columns. Only
failed compilations enter the annotation replay. Its table may have no
rows when every accepted export compiled. The study stops on a tool error
in an unedited program, so only mutant rows may record one. Each sampled
mutant contributes at most one execution. Every accepted mutant must either
run or fail to link in its last table, so Accepted equals Run plus Unlinked.
The original only_guarded_arm and at least one of its
mutants must have runtime "other". Every mutant with that outcome must
belong to the same program. For these rows the entire detail cell must
read 'Fatal error: exception Match_failure("case.ml", L, C)' with decimal
coordinates. The generator ignores detail elsewhere and rejects mutant
signals and runtime timeouts. The coordinates locate the match in each
export. The call argument still needs a source check.

Search-fault counts (``bench/results/search_faults/``, the four CSVs
``{baseline,ablation_other_type,results,annotated}.csv`` and ``manifest.tsv``, the
fault catalogue they were measured with, which ``bench/search_faults/`` may have
outgrown): reads leading provenance headers (``invargent``, ``compiler_sha256``, ``main_sha256``,
``baseline_sha256``, ``manifest_sha256``, ``ablation_sha256``, ``results_sha256``,
``fault_<id>``) and structured columns only; free-text ``detail`` cells are
deliberately not scanned. Closed allowlists require ``off_verdict`` in
``SEARCH_FAULT_OFF_VERDICTS``, ``on_verdict`` in ``SEARCH_FAULT_ON_VERDICTS``
whenever ``off_verdict == "accepted"`` (blank otherwise), ``diff_kind`` in
``SEARCH_FAULT_DIFF_KINDS``, ``answer_differs`` in ``{"yes", "no"}`` matching
the recomputed comparison against ``baseline.csv``, ``cli_verdict`` in
``SEARCH_FAULT_CLI_VERDICTS`` iff ``answer_differs == "yes"`` (blank otherwise),
and ``compile``/``link``/``runtime`` stages populated iff
``answer_differs == "yes"`` and ``on_verdict == "accepted"`` (rejecting
unreported ``signal``, ``timeout``, or ``other`` runtime outcomes). Every
``fault`` in ``manifest.tsv`` must cover every program in ``baseline.csv``
exactly once, and ``annotated.csv`` must cover every ``compile == "failed"``
row of ``results.csv`` exactly once. Missing or duplicate headers or rows,
mismatched digests, or out-of-set values fail closed before writing either
TeX output.

Rejection classification boundary: only rows with ``invargent`` in
``TABLE_VERDICTS`` (``accepts``, ``checker rejects``, ``rejects``, ``timeout``)
can enter the paper tables; any other outcome (such as ``killed``) fails closed
before writing ``numbers.tex`` or ``tables.tex``. Only rows with
``invargent == "rejects"`` are subdivided (``detail``, free-text ``note`` cells,
``bench/programs.tsv``, and non-``rejects`` outcomes are deliberately not
scanned). ``gen_numbers.py`` reads the required ``rejection_kind`` column
directly against the closed allowlist (``value_restriction``, ``parse_error``,
``search_failure``) and fails closed when ``rejection_kind`` is absent,
duplicated, missing a cell, blank or unknown on a ``rejects`` row, or non-blank
on a non-``rejects`` row.

Reference counts read only the ``expected_type`` cells of accepted rows.
The closed allowlist is ``yes`` (match), ``no`` (mismatch) and ``no target``
(missing reference). A missing or unknown verdict on an accepted row fails
before either TeX output is written.

Unconstrained-entry boundary (``entry_any.csv``): reads leading provenance
headers (``# clause_comparison:`` and ``# limits:``) and structured CSV
columns (``program``, ``tier``, ``entries_differ``, ``any_export``,
``answer_solves``, ``answer_solves_int``, ``any_expected``, and per-solver
``<s>``, ``<s>_model``, ``any_<s>``, ``any_<s>_model`` for the required solvers
and optional ``golem``); free-text columns such as ``root_preconditions`` and
``any_export_note`` are deliberately not scanned. Following
``bench/evaluate.py``'s ``entry_any_clause_comparison`` rule, a missing
``clause_comparison`` header defaults to ``"raw"`` and duplicate or unknown
values fail closed; because the paper reports differences up to bound-variable
renaming, ``clause_comparison`` must be ``"alpha-normalized"``. The single
``# limits:`` line must record ``each CHC solver <N> s`` exactly once, with
the same field syntax as results.csv. Closed allowlists require ``tier`` in ``TIERS``,
``entries_differ`` in ``{"yes", "no"}``, ``any_export`` equal to ``"ok"``,
answer-check cells in ``{"passes", "fails", "undecided"}``, ``any_expected`` in
``{"sat", "unsat", ""}``, solver verdicts in ``RAN``, and model-check cells in
``{"passes", "fails", "undecided"}`` on ``sat`` rows and blank otherwise.
Missing or duplicate headers or columns, malformed rows, or out-of-set values
fail closed before writing either TeX file.

Ablation boundary (``ablation.csv``): reads the single leading
``# strategies: ...``, ``# ablation_mode: ...``, ``# ablation_flags: ...``, and
``# limit: ...`` provenance lines, counts any ``# recheck ...:`` provenance
lines, and reads structured CSV columns (``program``, ``tier``, ``strategy``,
``outcome``, ``baseline``, ``detail`` on ``none`` rows for its ``reached: ``
prefix only, and ``first_outcome`` when any serial recheck is recorded);
free-text diagnostic ``detail`` on non-``none`` rows and ``budget_hints`` are
deliberately not scanned. ``# ablation_flags:`` must include ``-no_check``,
``# limit:`` must record ``InvarGenT <N> s per run``, and ``first_outcome`` must
be present exactly when there are recheck headers. The first pass can use
the legacy format. Every later header must start with
``# recheck (`--recheck`): [preserves first_outcome] ``. An unmarked later
pass may have overwritten the initial outcomes. The rest of the line is
ignored. Closed allowlists require ``tier`` in ``TIERS``, ``ablation_mode``
in ``{"reached", "full"}``, unique ``(program, strategy)`` rows, a ``none``
baseline row for every program, a row for every reached strategy (or every
registered strategy when ``reached`` is ``unknown`` or ``ablation_mode`` is
``full``) plus ``all`` for every ablated program, ``none`` outcomes in
``ABLATION_BASE_OUTCOMES``, non-``none`` outcomes in ``ABLATION_ATOM_OUTCOMES``
or ``unstable (<first>, then <second>)`` (or bare ``unstable``),
``first_outcome`` (when present) blank, ``not run``, or a valid cell outcome,
and every reached or non-``none`` strategy in the header registry (plus
``no_cycles`` and ``all``). Missing or duplicate headers or columns,
malformed rows, or out-of-set values fail closed before writing either TeX
file.

Cross-host summary boundary (``cross_host.json``): written by
``bench/regenerate.py compare``. When absent from the results directory (as in
a fresh single-host evaluation), the ``CrossHost*`` macros stay ``\tbd{}``.
When present (including dangling links), the parser rejects duplicate JSON
keys and non-finite constants, requires a JSON object with ``subset`` equal to
``false``, ``measured_revision`` matching ``toolchain.txt``, ``table_sha256``
matching the exact SHA-256 digests of the four CSV tables (``results.csv``,
``entry_any.csv``, ``floor_division.csv``, ``ablation.csv``), ``paired_by_table``
and ``paired_rows`` matching those four tables' row counts, and
``linux_over_mac`` carrying ``results`` and ``floor_division`` groups whose
``count`` matches completed runs taking at least 1 s on the Mac (null
statistics when ``count`` is 0; finite nonnegative ordered statistics when
``count`` is positive, equal when ``count`` is 1). ``repeats_seconds``,
``publication_revision``, ``baseline_*``, and ``note`` fields are deliberately
not read. A stale digest or malformed summary fails closed before writing
either TeX file.
"""
import argparse
from collections import Counter
import csv
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import re
import statistics
import sys

TIERS = ["dsolve", "gadt", "sprint"]
TIER_NAMES = {"dsolve": "DSolve", "gadt": "GADT", "sprint": "Sprint", "all": "All"}
SOLVERS = ["spacer", "spacer_int", "eldarica"]
SOLVER_NAMES = {"spacer": "Spacer", "spacer_int": "Spacer (Int)",
                "eldarica": "Eldarica", "golem": "Golem"}
SOLVER_PROSE_NAMES = {
    "spacer": "Spacer",
    "spacer_int": "Spacer on the integer reading",
    "eldarica": "Eldarica",
    "golem": "Golem",
}
SOLVER_CITATIONS = {
    "spacer": "komuravelli2014smt",
    "eldarica": "hojjat2018eldarica",
    "golem": "blicha2023golem",
}
# The rows of Table 1 of the Liquid Types paper, in its order.
MAIN = ["liquid_dotprod", "liquid_bcopy", "liquid_bsearch", "liquid_queen",
        "liquid_isort", "liquid_tower", "liquid_matmult", "liquid_heapsort",
        "liquid_fft", "liquid_simplex", "liquid_gauss"]
TBD = r"\tbd{}"
TABLE_VERDICTS = {
    "accepts": "accepts",
    "rejects": "search fails",
    "checker rejects": "checker rej.",
    "timeout": "timeout",
}
REJECTION_KINDS = frozenset({"value_restriction", "parse_error", "search_failure"})
REFERENCE_VERDICTS = frozenset({"yes", "no", "no target"})
# A solver that ran has one of these verdicts; any other cell says why it
# did not run.
RAN = ("sat", "unsat", "unknown", "timeout", "error")
RAN_SET = frozenset(RAN)
CHECK_VERDICTS = frozenset({"passes", "fails", "undecided"})
ENTRY_EXPECTED_VERDICTS = frozenset({"sat", "unsat", ""})
ABLATION_BASE_OUTCOMES = frozenset({"accepts", "rejects", "timeout", "killed"})
ABLATION_ATOM_OUTCOMES = frozenset({
    "same", "accepts", "rejects", "other type", "timeout", "killed"
})
ABLATION_UNSTABLE_RE = re.compile(r"^unstable \(([^,]+), then ([^)]+)\)$")
ABLATION_MODES = frozenset({"reached", "full"})
INFER_LIMIT_RE = re.compile(r"(?:^|, )InvarGenT ([0-9]+) s per program(?=, |$)")
VERIFY_LIMIT_RE = re.compile(r"(?:^|, )-verify ([0-9]+) s per program(?=, |$)")
CHC_LIMIT_RE = re.compile(r"(?:^|, )each CHC solver ([0-9]+) s(?=, |$)")
ABLATION_LIMIT_RE = re.compile(r"^InvarGenT ([0-9]+) s per run(?:, |$)")
ABLATION_RECHECK_RE = re.compile(r"^recheck\b[^:]*:")
PRESERVING_RECHECK = "recheck (`--recheck`): [preserves first_outcome] "
SEARCH_FAULT_OFF_VERDICTS = frozenset({
    "accepted", "search_failure", "value_restriction", "parse_error",
    "timeout", "tool_error",
})
SEARCH_FAULT_ON_VERDICTS = frozenset({"accepted", "refuted", "undecided"})
SEARCH_FAULT_DIFF_KINDS = frozenset({
    "unchanged", "lost", "new_accept", "sig_changed", "ml_only", "both_failed",
})
SEARCH_FAULT_CLI_VERDICTS = frozenset({
    "accepted_same", "accepted_other", "refuted", "undecided",
    "search_failure", "value_restriction", "parse_error", "timeout", "tool_error",
})
SEARCH_FAULT_LABELS = {
    "01_tighten_no_norm_by_lcd": "Omit denominator clearing before rounding",
    "02_dropped_residue": "Drop hidden min/max residual check",
    "03_dropped_branch": "Drop discarded-branch check",
    "04_erased_reachable_arm": "Erase guarded real-code arms",
    "05_toplevel_hidden_poly": "Export hidden pattern type",
    "06_abd_no_scope_check": "Omit abduction scope guard",
    "07_abd_ignore_quant_viol": "Ignore quantifier violations",
    "08_abd_omit_validate_opti_vars": "Omit extremum vars from validation",
    "09_abd_omit_chi_pos_validate": "Omit recursive-call branch validation",
    "10_abd_omit_concl_ineqn": "Omit conclusion inequalities",
    "11_disjelim_no_validate": "Omit cross-branch arm check in disjelim",
    "12_prune_no_entails": "Omit equivalence check in pruning",
}
ABDUCTION_STRATEGIES = (
    "unsplit_retry",
    "fixed_for_retry",
    "keep_discarded_retry",
    "hidden_witness_bounds",
)
HIGHLIGHT_STRATEGIES = (
    "hidden_witness_bounds",
    "fixed_for_retry",
    "unsplit_retry",
    "keep_discarded_retry",
    "guard_erasure",
    "recover_caller",
    "call_inputs",
)
NO_CYCLES_VARIANT = "no_cycles"
# What a failed `-verify` run fails on, in the words of the paper.
ROUND_TRIP_CLASSES = {
    "no_convergence": "a search that does not converge",
    "no_answer": "a search that finds no answer",
    "contradiction": "a contradiction with the contract",
    "less_general": "an interface more general than the inferred type",
    "contract_undecided": "an undecided comparison with the interface",
    "refuted": "an answer that the checker refutes",
    "undecided": "an answer that the checker leaves undecided",
    "timeout": "the time limit of %s",
}
CROSS_HOST_TABLES = ("results", "entry_any", "floor_division", "ablation")
CROSS_HOST_MACROS = (
    "CrossHostPairedRows",
    "CrossHostManifestTimed",
    "CrossHostManifestMedian",
    "CrossHostManifestMin",
    "CrossHostManifestMax",
    "CrossHostManifestTiming",
)


def is_unstable_outcome(value):
    if value == "unstable":
        return True
    m = ABLATION_UNSTABLE_RE.match(value)
    if not m:
        return False
    first, second = m.group(1), m.group(2)
    return (
        first in ABLATION_ATOM_OUTCOMES
        and second in ABLATION_ATOM_OUTCOMES
        and first != "same"
        and first != second
    )


def is_valid_ablation_cell_outcome(value):
    return value in ABLATION_ATOM_OUTCOMES or is_unstable_outcome(value)


def is_valid_ablation_first_outcome(value):
    return value in ("", "not run") or is_valid_ablation_cell_outcome(value)


def read_csv_table(csv_path, label):
    """Read a CSV file with optional leading `#` provenance comments.

    Returns (header_lines, fieldnames, rows), failing closed on duplicate
    columns, rows with extra cells, or a header whose compiler has no known commit.
    """
    header = []
    with open(csv_path, encoding="utf-8", newline="") as f:
        lines = iter(f)
        first = None
        for line in lines:
            if line.startswith("#"):
                header.append(line[1:].strip())
            else:
                first = line
                break
        if first is not None:
            reader = csv.DictReader(itertools.chain([first], lines))
            fieldnames = list(reader.fieldnames or [])
            rows = list(reader)
        else:
            fieldnames, rows = [], []
    revision = parse_header_meta(header, {"invargent"}, label).get("invargent")
    if revision is not None and not re.fullmatch("[0-9a-f]{40}", revision):
        raise ValueError(
            "%s: must name a full, clean compiler commit, found %r" % (label, revision)
        )
    seen_fields = set()
    dup_fields = []
    for col in fieldnames:
        if col in seen_fields and col not in dup_fields:
            dup_fields.append(col)
        seen_fields.add(col)
    if dup_fields:
        raise ValueError(
            "%s has duplicate CSV columns: %s" % (label, ", ".join(dup_fields))
        )
    for idx, row in enumerate(rows, start=1):
        if None in row:
            raise ValueError(
                "%s row %d (%s): malformed CSV row (extra cells)"
                % (label, idx, row.get("program", "?"))
            )
    return header, fieldnames, rows


def parse_header_meta(header, keys, label):
    """Extract `key: value` provenance entries for `keys`, rejecting duplicates."""
    meta = {}
    for line in header:
        if ":" not in line:
            continue
        key, val = line.split(":", 1)
        key = key.strip()
        if key not in keys:
            continue
        if key in meta:
            raise ValueError(
                "%s: duplicate provenance header key %r" % (label, key)
            )
        meta[key] = val.strip()
    return meta


def entry_any_clause_comparison(header):
    """Match bench/evaluate.py's clause_comparison semantics on entry_any.csv."""
    meta = parse_header_meta(header, frozenset({"clause_comparison"}), "entry_any.csv")
    mode = meta.get("clause_comparison", "raw")
    if mode not in ("alpha-normalized", "raw"):
        raise ValueError(
            "entry_any.csv: unknown clause_comparison mode %r" % mode
        )
    return mode


def join_prose(items):
    if len(items) <= 1:
        return "".join(items)
    if len(items) == 2:
        return "%s and %s" % (items[0], items[1])
    return "%s, and %s" % (", ".join(items[:-1]), items[-1])


def reading_suffix(solver):
    return "" if solver == "spacer" else "_int"


def optional_golem(fieldnames, columns, label):
    """Return ["golem"] if the table has all of Golem's columns, [] if none."""
    missing = [c for c in columns if c not in fieldnames]
    if len(missing) == len(columns):
        return []
    if missing:
        raise ValueError(
            "%s has incomplete golem columns (missing: %s)"
            % (label, ", ".join(missing))
        )
    return ["golem"]


def load_entry_any(csv_path):
    """Load and validate bench/results/entry_any.csv."""
    if not os.path.isfile(csv_path):
        raise ValueError("entry_any.csv is missing at %s" % csv_path)
    header, fieldnames, rows = read_csv_table(csv_path, "entry_any.csv")
    cmp_mode = entry_any_clause_comparison(header)
    if cmp_mode != "alpha-normalized":
        raise ValueError(
            "entry_any.csv: clause_comparison is %r (expected 'alpha-normalized'; "
            "rerun bench/evaluate.py --entry any)" % cmp_mode
        )
    limits_val = limits_header(header, "entry_any.csv")
    limits = CHC_LIMIT_RE.findall(limits_val)
    if not limits:
        raise ValueError(
            "entry_any.csv: '# limits:' header lacks 'each CHC solver <N> s': %r"
            % limits_val
        )
    if len(limits) != 1:
        raise ValueError("entry_any.csv: expected one CHC solver time limit")
    chc_timeout_sec = int(limits[0])
    entry_solvers = SOLVERS + optional_golem(
        fieldnames, ("golem", "golem_model", "any_golem", "any_golem_model"),
        "entry_any.csv")
    required = [
        "program", "tier", "entries_differ", "any_export",
        "answer_solves", "answer_solves_int", "any_expected",
    ]
    for s in entry_solvers:
        required.extend([s, s + "_model", "any_" + s, "any_" + s + "_model"])
    missing = [c for c in required if c not in fieldnames]
    if missing:
        raise ValueError(
            "entry_any.csv has no column for %s: rerun bench/evaluate.py --entry any"
            % ", ".join(missing)
        )
    seen_programs = set()
    for idx, r in enumerate(rows, start=1):
        for col in required:
            if r.get(col) is None:
                raise ValueError(
                    "entry_any.csv row %d (%s): malformed CSV row (missing %r cell)"
                    % (idx, r.get("program", "?"), col)
                )
        prog = r["program"]
        if not prog:
            raise ValueError("entry_any.csv row %d: blank program name" % idx)
        if prog in seen_programs:
            raise ValueError("entry_any.csv: duplicate program %r" % prog)
        seen_programs.add(prog)
        if r["tier"] not in TIERS:
            raise ValueError(
                "entry_any.csv %s: invalid tier %r" % (prog, r["tier"])
            )
        if r["entries_differ"] not in ("yes", "no"):
            raise ValueError(
                "entry_any.csv %s: invalid entries_differ %r (expected 'yes' or 'no')"
                % (prog, r["entries_differ"])
            )
        if r["any_export"] != "ok":
            raise ValueError(
                "entry_any.csv %s: unsupported any_export %r (expected 'ok')"
                % (prog, r["any_export"])
            )
        for col in ("answer_solves", "answer_solves_int"):
            if r[col] not in CHECK_VERDICTS:
                raise ValueError(
                    "entry_any.csv %s: invalid %s %r" % (prog, col, r[col])
                )
        if r["any_expected"] not in ENTRY_EXPECTED_VERDICTS:
            raise ValueError(
                "entry_any.csv %s: invalid any_expected %r"
                % (prog, r["any_expected"])
            )
        for s in entry_solvers:
            for verdict_col, model_col in ((s, s + "_model"), ("any_" + s, "any_" + s + "_model")):
                v = r[verdict_col]
                m = r[model_col]
                if v not in RAN_SET:
                    raise ValueError(
                        "entry_any.csv %s: invalid %s %r" % (prog, verdict_col, v)
                    )
                if v == "sat":
                    if m not in CHECK_VERDICTS:
                        raise ValueError(
                            "entry_any.csv %s: invalid %s %r for sat verdict"
                            % (prog, model_col, m)
                        )
                elif m != "":
                    raise ValueError(
                        "entry_any.csv %s: unexpected %s %r for %s=%r"
                        % (prog, model_col, m, verdict_col, v)
                    )
    return entry_solvers, rows, chc_timeout_sec


def load_ablation(csv_path):
    """Load and validate bench/results/ablation.csv."""
    if not os.path.isfile(csv_path):
        raise ValueError("ablation.csv is missing at %s" % csv_path)
    header, fieldnames, rows = read_csv_table(csv_path, "ablation.csv")
    meta = parse_header_meta(
        header,
        frozenset({"strategies", "ablation_mode", "ablation_flags", "limit"}),
        "ablation.csv",
    )
    if "strategies" not in meta:
        raise ValueError("ablation.csv: missing '# strategies:' header line")
    recorded_strats = [
        s.strip() for s in meta["strategies"].split(",") if s.strip()
    ]
    if not recorded_strats:
        raise ValueError("ablation.csv: empty '# strategies:' header line")
    if len(set(recorded_strats)) != len(recorded_strats):
        raise ValueError("ablation.csv: duplicate strategy names in '# strategies:' header")
    recorded_set = set(recorded_strats)
    missing_highlights = [s for s in HIGHLIGHT_STRATEGIES if s not in recorded_set]
    if missing_highlights:
        raise ValueError(
            "ablation.csv: '# strategies:' header is missing expected strategies: %s"
            % ", ".join(missing_highlights)
        )
    if "ablation_mode" not in meta:
        raise ValueError("ablation.csv: missing '# ablation_mode:' header line")
    ablation_mode = meta["ablation_mode"]
    if ablation_mode not in ABLATION_MODES:
        raise ValueError(
            "ablation.csv: invalid '# ablation_mode:' %r (expected one of %s)"
            % (ablation_mode, ", ".join(sorted(ABLATION_MODES)))
        )
    if "ablation_flags" not in meta:
        raise ValueError("ablation.csv: missing '# ablation_flags:' header line")
    ablation_flags = meta["ablation_flags"].split()
    if "-no_check" not in ablation_flags:
        raise ValueError(
            "ablation.csv: '# ablation_flags:' must include '-no_check' (got %r)"
            % meta["ablation_flags"]
        )
    if "limit" not in meta:
        raise ValueError("ablation.csv: missing '# limit:' header line")
    limit_match = ABLATION_LIMIT_RE.match(meta["limit"])
    if not limit_match:
        raise ValueError(
            "ablation.csv: '# limit:' header lacks 'InvarGenT <N> s per run': %r"
            % meta["limit"]
        )
    ablation_timeout_sec = int(limit_match.group(1))
    rechecks = [h for h in header if ABLATION_RECHECK_RE.match(h)]
    recheck_count = len(rechecks)
    if any(not h.startswith(PRESERVING_RECHECK) for h in rechecks[1:]):
        raise ValueError(
            "ablation.csv: found %d '--recheck' header lines, but a pass after "
            "the first may have overwritten first_outcome. Rerun --ablation."
            % recheck_count
        )
    required = ["program", "tier", "strategy", "outcome", "baseline", "detail"]
    missing = [c for c in required if c not in fieldnames]
    if missing:
        raise ValueError(
            "ablation.csv has no column for %s: rerun bench/evaluate.py --ablation"
            % ", ".join(missing)
        )
    has_first_outcome = "first_outcome" in fieldnames
    if recheck_count and not has_first_outcome:
        raise ValueError(
            "ablation.csv: '# recheck' header is present without a 'first_outcome' column"
        )
    if recheck_count == 0 and has_first_outcome:
        raise ValueError(
            "ablation.csv: 'first_outcome' column is present without a '# recheck' header"
        )
    checked_cols = required + (["first_outcome"] if has_first_outcome else [])
    allowed_strategies = recorded_set | {NO_CYCLES_VARIANT, "all"}
    seen_pairs = set()
    base = {}
    cells = {}
    tier_of = {}
    for idx, r in enumerate(rows, start=1):
        for col in checked_cols:
            if r.get(col) is None:
                raise ValueError(
                    "ablation.csv row %d (%s): malformed CSV row (missing %r cell)"
                    % (idx, r.get("program", "?"), col)
                )
        prog = r["program"]
        strat = r["strategy"]
        if not prog:
            raise ValueError("ablation.csv row %d: blank program name" % idx)
        if r["tier"] not in TIERS:
            raise ValueError("ablation.csv %s: invalid tier %r" % (prog, r["tier"]))
        if prog in tier_of and tier_of[prog] != r["tier"]:
            raise ValueError(
                "ablation.csv %s: conflicting tiers %r and %r"
                % (prog, tier_of[prog], r["tier"])
            )
        tier_of[prog] = r["tier"]
        pair = (prog, strat)
        if pair in seen_pairs:
            raise ValueError(
                "ablation.csv %s: duplicate row for strategy %r" % (prog, strat)
            )
        seen_pairs.add(pair)
        first_outcome = r["first_outcome"] if has_first_outcome else ""
        if not is_valid_ablation_first_outcome(first_outcome):
            raise ValueError(
                "ablation.csv %s (%s): invalid first_outcome %r"
                % (prog, strat, first_outcome)
            )
        if strat == "none":
            if r["outcome"] not in ABLATION_BASE_OUTCOMES:
                raise ValueError(
                    "ablation.csv %s: invalid baseline outcome %r" % (prog, r["outcome"])
                )
            if r["baseline"] != r["outcome"]:
                raise ValueError(
                    "ablation.csv %s: baseline %r disagrees with none outcome %r"
                    % (prog, r["baseline"], r["outcome"])
                )
            detail = r["detail"]
            if not detail.startswith("reached: "):
                raise ValueError(
                    "ablation.csv %s: none row detail %r lacks 'reached: ' prefix"
                    % (prog, detail)
                )
            raw_reached = detail[len("reached: "):]
            if raw_reached == "unknown":
                reached_list = None
            else:
                reached_list = [s for s in raw_reached.split(",") if s]
                unknown_reached = [s for s in reached_list if s not in recorded_set]
                if unknown_reached:
                    raise ValueError(
                        "ablation.csv %s: unknown reached strategies %s"
                        % (prog, ", ".join(unknown_reached))
                    )
            base[prog] = {
                "tier": r["tier"],
                "outcome": r["outcome"],
                "reached": reached_list,
                "flags": r.get("flags"),
            }
        else:
            if strat not in allowed_strategies:
                raise ValueError(
                    "ablation.csv %s: unknown strategy %r" % (prog, strat)
                )
            if not is_valid_ablation_cell_outcome(r["outcome"]):
                raise ValueError(
                    "ablation.csv %s (%s): invalid outcome %r"
                    % (prog, strat, r["outcome"])
                )
            if r["baseline"] not in ABLATION_BASE_OUTCOMES:
                raise ValueError(
                    "ablation.csv %s (%s): invalid baseline %r"
                    % (prog, strat, r["baseline"])
                )
            cells[pair] = {
                "tier": r["tier"],
                "outcome": r["outcome"],
                "baseline": r["baseline"],
                "first_outcome": first_outcome,
                "flags": r.get("flags"),
            }
    for (prog, strat), cell in cells.items():
        if prog not in base:
            raise ValueError(
                "ablation.csv %s: strategy row %r has no baseline 'none' row"
                % (prog, strat)
            )
        if cell["baseline"] != base[prog]["outcome"]:
            raise ValueError(
                "ablation.csv %s (%s): baseline %r disagrees with none outcome %r"
                % (prog, strat, cell["baseline"], base[prog]["outcome"])
            )
        if cell["flags"] != base[prog]["flags"]:
            raise ValueError(
                "ablation.csv %s (%s): flags %r disagree with none flags %r"
                % (prog, strat, cell["flags"], base[prog]["flags"])
            )
    for prog, b in base.items():
        if b["outcome"] in ("timeout", "killed"):
            continue
        expected_strats = (
            recorded_strats if (ablation_mode == "full" or b["reached"] is None)
            else b["reached"]
        )
        missing_strats = [s for s in expected_strats if (prog, s) not in cells]
        if missing_strats:
            raise ValueError(
                "ablation.csv %s: missing ablation cells for reached strategies: %s"
                % (prog, ", ".join(missing_strats))
            )
        if (prog, "all") not in cells:
            raise ValueError(
                "ablation.csv %s: ablated program is missing its 'all' row" % prog
            )
    return recorded_strats, base, cells, ablation_timeout_sec, recheck_count


def rejection_kind(row):
    """Return the rejection kind for a `rejects` row, or None for other outcomes.

    Reads the required `rejection_kind` column directly, failing closed when the
    column or cell is missing, unknown, or non-blank on a non-`rejects` row.
    """
    outcome = row["invargent"]
    if "rejection_kind" not in row:
        raise ValueError(
            "%s: missing 'rejection_kind' column"
            % row.get("program", "?")
        )
    kind = row["rejection_kind"]
    if kind is None:
        raise ValueError(
            "%s: malformed CSV row (missing 'rejection_kind' cell)"
            % row.get("program", "?")
        )
    if outcome != "rejects":
        if kind != "":
            raise ValueError(
                "%s: unexpected rejection_kind %r for invargent=%r"
                % (row.get("program", "?"), kind, outcome)
            )
        return None
    if kind not in REJECTION_KINDS:
        raise ValueError(
            "%s: invalid rejection_kind %r for rejected row (expected one of %s)"
            % (row.get("program", "?"), kind, ", ".join(sorted(REJECTION_KINDS)))
        )
    return kind


def tex(s):
    return s.replace("_", r"\_")


def brk(s):
    """A program name that may break after an underscore."""
    return s.replace("_", r"\_\allowbreak ")


def word(n):
    """A macro-name suffix for a count: letters only."""
    return "".join("abcdefghij"[int(d)] for d in str(n))


def recorded(rows, column, summarize=sum):
    values = [r.get(column) for r in rows]
    return TBD if any(v in (None, "") for v in values) else summarize(map(int, values))


def longest_checks(accepted_rows):
    """Order by checker time, the longest first. A tie goes to the earlier name."""
    return sorted(accepted_rows, key=lambda r: (-float(r.get("checker_time") or 0), r["program"]))


def checker_cost(accepted_rows):
    """The checker's share of the accepted runs, as macro names and values.

    Every figure is open unless each accepted row records a checker time:
    the prose states them over all accepted programs.
    """
    names = ("CheckerTotalTime", "AllTotalTime", "CheckerMedianTime",
             "CheckerSlowestList", "CheckerSlowestTime", "CheckerOtherTime")
    if not accepted_rows or any(not r.get("checker_time") for r in accepted_rows):
        return dict.fromkeys(names, TBD)
    checks = [float(r["checker_time"]) for r in accepted_rows]
    ordered = longest_checks(accepted_rows)
    slowest = ordered[:2]
    return dict(zip(names, (
        "%.1f" % sum(checks),
        "%.1f" % sum(float(r["infer_time"]) for r in accepted_rows),
        "%.3f" % statistics.median(checks),
        " and ".join(r"\texttt{%s} (%s\,s)" % (brk(r["program"]), r["checker_time"])
                     for r in slowest),
        "%.1f" % sum(float(r["checker_time"]) for r in slowest),
        ordered[2]["checker_time"] if len(ordered) > 2 else TBD,
    )))


def programs_with(values):
    return sum(v > 0 for v in values)


def existential_heads(r):
    return r["existential"] not in ("", "0")


# The type inferred for this exact-division control asks for an even length, so
# the checker accepts it. Compilers before #1246 left that out of the type.
EVEN_CONTROL = "liquid_heapsort"


def floor_counts(root, results_dir, revision, manifest):
    label = "floor_division.csv"
    header, _, rows = read_csv_table(os.path.join(results_dir, label), label)
    meta = parse_header_meta(header, {"invargent"}, label)
    if not revision or meta.get("invargent") != revision:
        raise ValueError(f"{label}: revision differs from toolchain.txt")

    # A partial rerun can omit a caller and both of its generated variants.
    # Identify the cohort independently of the rows the run produced.
    controls = (Path(root) / "examples").glob("*_exact.gadt")
    callers = {p.name[:-len("_exact.gadt")] for p in controls}
    if not callers:
        raise ValueError(f"{label}: no exact controls under examples/")
    plain = set(MAIN) - callers
    expected = {(p, "original") for p in plain}
    for p in callers:
        if manifest.get(p, {}).get("tier") != "dsolve":
            raise ValueError(f"{label}: no DSolve program for {p}_exact")
        expected.add((p, "original"))
        for form in ("existential", "universal"):
            expected.add((p, form))
            for edit in (Path(root) / "bench" / "floor").glob(f"{p}.{form}.*.gadt"):
                expected.add((p, edit.name))

    outcomes = {}
    for row in rows:
        key = row.get("program"), row.get("variant")
        if key not in expected or key in outcomes:
            raise ValueError(f"{label}: unexpected or duplicate run {key}")
        outcome = row.get("outcome")
        if outcome not in TABLE_VERDICTS:
            raise ValueError(f"{label}: invalid outcome {outcome!r} for {key}")
        outcomes[key] = outcome
    if missing := expected - outcomes.keys():
        raise ValueError(f"{label}: missing runs {sorted(missing)}")
    for (program, variant), outcome in outcomes.items():
        if variant == "original":
            baseline = "checker rejects" if program in callers else "accepts"
            if outcome != baseline and (program, outcome) != (EVEN_CONTROL, "accepts"):
                raise ValueError(f"{label}: expected {baseline} for {program} control")
        elif outcome == "checker rejects":
            raise ValueError(f"{label}: checker refuted {program} {variant}, revisit Q3")

    fft = [manifest[p] for p in callers if p.startswith("liquid_fft")]
    return {
        "Runs": len(rows),
        "Plain": len(plain),
        "Callers": len(callers),
        "Refuted": sum(outcomes[p, "original"] == "checker rejects" for p in callers),
        "Existential": sum(outcomes[p, "existential"] == "accepts" for p in callers),
        "Universal": sum(outcomes[p, "universal"] == "accepts" for p in callers),
        "Fft": len(fft),
        "FftHeads": sum(existential_heads(r) for r in fft),
    }, rows


def parse_strict_json(raw, label):
    """Parse JSON text, rejecting duplicate keys and non-finite constants."""
    def reject_constant(token):
        raise ValueError(f"{label}: invalid JSON constant {token!r}")

    def reject_duplicates(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise ValueError(f"{label}: duplicate JSON key {key!r}")
            result[key] = value
        return result

    try:
        return json.loads(
            raw,
            parse_constant=reject_constant,
            object_pairs_hook=reject_duplicates,
        )
    except json.JSONDecodeError as exc:
        raise ValueError(f"{label}: invalid JSON: {exc}") from exc


def _is_exact_int(value):
    return isinstance(value, int) and not isinstance(value, bool)


def _timed_cohort_count(rows, column, verdict, label):
    count = 0
    for row in rows:
        if row[verdict] in ("timeout", "killed"):
            continue
        raw = row.get(column)
        try:
            seconds = float(raw)
        except (TypeError, ValueError) as exc:
            raise ValueError(
                f"{label}: invalid {column} {raw!r} for {row.get('program', '?')}"
            ) from exc
        if not math.isfinite(seconds) or seconds < 0:
            raise ValueError(
                f"{label}: invalid {column} {raw!r} for {row.get('program', '?')}"
            )
        if seconds >= 1:
            count += 1
    return count


def _validate_timing_group(group, expected_count, name, label):
    if not isinstance(group, dict) or set(group) != {"count", "median", "min", "max"}:
        raise ValueError(f"{label}: invalid linux_over_mac.{name} entry")
    count = group["count"]
    if not _is_exact_int(count) or count < 0:
        raise ValueError(f"{label}: invalid linux_over_mac.{name}.count {count!r}")
    if count != expected_count:
        raise ValueError(
            f"{label}: linux_over_mac.{name}.count is {count} "
            f"(expected {expected_count} from {name}.csv)"
        )
    med, lo, hi = group["median"], group["min"], group["max"]
    if count == 0:
        if med is not None or lo is not None or hi is not None:
            raise ValueError(
                f"{label}: linux_over_mac.{name} has count 0 with non-null statistics"
            )
        return 0, None, None, None
    vals = []
    for field, val in (("median", med), ("min", lo), ("max", hi)):
        if (
            isinstance(val, bool)
            or not isinstance(val, (int, float))
            or not math.isfinite(val)
            or val < 0
        ):
            raise ValueError(
                f"{label}: invalid linux_over_mac.{name}.{field} {val!r}"
            )
        vals.append(float(val))
    med_f, lo_f, hi_f = vals
    if not (lo_f <= med_f <= hi_f):
        raise ValueError(
            f"{label}: linux_over_mac.{name} statistics out of order "
            f"(min={lo_f}, median={med_f}, max={hi_f})"
        )
    if count == 1 and not (lo_f == med_f == hi_f):
        raise ValueError(
            f"{label}: linux_over_mac.{name} singleton statistics must be equal "
            f"(min={lo_f}, median={med_f}, max={hi_f})"
        )
    return count, med_f, lo_f, hi_f


def load_cross_host(results_dir, revision, table_counts, manifest_rows, floor_rows):
    """Load and validate bench/results/cross_host.json if present."""
    label = "cross_host.json"
    summary_path = os.path.join(results_dir, label)
    if not os.path.lexists(summary_path):
        return dict.fromkeys(CROSS_HOST_MACROS, TBD)
    with open(summary_path, encoding="utf-8") as f:
        raw = f.read()
    summary = parse_strict_json(raw, label)
    if not isinstance(summary, dict):
        raise ValueError(f"{label}: expected a JSON object")
    if summary.get("subset") is not False:
        raise ValueError(f"{label}: subset must be false")
    measured = summary.get("measured_revision")
    if (
        not isinstance(measured, str)
        or not re.fullmatch("[0-9a-f]{40}", measured)
        or not revision
        or measured != revision
    ):
        raise ValueError(
            f"{label}: measured_revision {measured!r} differs from toolchain.txt {revision!r}"
        )
    digests = summary.get("table_sha256")
    expected_files = {name + ".csv" for name in CROSS_HOST_TABLES}
    if not isinstance(digests, dict) or set(digests) != expected_files:
        raise ValueError(
            f"{label}: table_sha256 must map {', '.join(sorted(expected_files))}"
        )
    for name in CROSS_HOST_TABLES:
        filename = name + ".csv"
        recorded = digests[filename]
        if not isinstance(recorded, str) or not re.fullmatch("[0-9a-f]{64}", recorded):
            raise ValueError(f"{label}: invalid SHA-256 for {filename}: {recorded!r}")
        with open(os.path.join(results_dir, filename), "rb") as f:
            actual = hashlib.sha256(f.read()).hexdigest()
        if recorded != actual:
            raise ValueError(
                f"{label}: stale summary ({filename} SHA-256 expected {recorded}, "
                f"actual {actual})"
            )
    by_table = summary.get("paired_by_table")
    if not isinstance(by_table, dict) or set(by_table) != set(CROSS_HOST_TABLES):
        raise ValueError(
            f"{label}: paired_by_table must map {', '.join(CROSS_HOST_TABLES)}"
        )
    for name in CROSS_HOST_TABLES:
        count = by_table[name]
        if not _is_exact_int(count) or count != table_counts[name]:
            raise ValueError(
                f"{label}: paired_by_table.{name} is {count!r} "
                f"(expected {table_counts[name]})"
            )
    paired_rows = summary.get("paired_rows")
    expected_total = sum(table_counts.values())
    if not _is_exact_int(paired_rows) or paired_rows != expected_total:
        raise ValueError(
            f"{label}: paired_rows is {paired_rows!r} (expected {expected_total})"
        )
    ratios = summary.get("linux_over_mac")
    if not isinstance(ratios, dict) or set(ratios) != {"results", "floor_division"}:
        raise ValueError(f"{label}: linux_over_mac must map results and floor_division")
    manifest_ge1 = _timed_cohort_count(manifest_rows, "infer_time", "invargent", "results.csv")
    floor_ge1 = _timed_cohort_count(floor_rows, "time", "outcome", "floor_division.csv")
    res_count, res_med, res_lo, res_hi = _validate_timing_group(
        ratios["results"], manifest_ge1, "results", label
    )
    _validate_timing_group(ratios["floor_division"], floor_ge1, "floor_division", label)
    if res_count == 0:
        med_s = lo_s = hi_s = "--"
        timing_prose = (
            r"No completed manifest run took at least 1\,s on the Mac, "
            "so we report no ratio of Linux to Mac time."
        )
    elif res_count == 1:
        med_s = lo_s = hi_s = "%.2f" % res_med
        timing_prose = (
            r"For the 1 completed manifest run taking at least 1\,s on the Mac, "
            "the ratio of Linux to Mac time is %s." % med_s
        )
    else:
        med_s, lo_s, hi_s = "%.2f" % res_med, "%.2f" % res_lo, "%.2f" % res_hi
        timing_prose = (
            r"For the %d completed manifest runs taking at least 1\,s on the Mac, "
            "the median ratio of Linux to Mac time is %s (range %s--%s)."
            % (res_count, med_s, lo_s, hi_s)
        )
    return {
        "CrossHostPairedRows": str(paired_rows),
        "CrossHostManifestTimed": str(res_count),
        "CrossHostManifestMedian": med_s,
        "CrossHostManifestMin": lo_s,
        "CrossHostManifestMax": hi_s,
        "CrossHostManifestTiming": timing_prose,
    }


def mutation_counts(directory):
    """Join each result to one frozen edit, then replay failed compiles only."""
    plan_path = os.path.join(directory, "plan.csv")
    with open(plan_path, "rb") as f:
        digest = hashlib.sha256(f.read()).hexdigest()
    _, _, plan = read_csv_table(plan_path, "mutation/plan.csv")

    def indexed(rows, fields):
        data = {}
        for r in rows:
            if any(r.get(f) is None for f in ("program", "edit", "start", "end", *fields)):
                raise ValueError("mutation: missing cell")
            key = (r["program"], r["edit"], r["start"], r["end"])
            if key in data:
                raise ValueError(f"mutation: duplicate row {key}")
            data[key] = r
        return data

    planned = indexed(plan, ["tests"])
    originals = {r["program"]: r for r in plan if r["edit"] == "original"}
    edits = {key for key in planned if key[1] not in ("original", "excluded")}
    if (not edits or any(k[0] not in originals or k[1] not in
                         ("guard", "literal", "premise", "index") for k in edits)
            or any(not r["tests"].isdigit() for r in originals.values())):
        raise ValueError("mutation: invalid plan")

    def load(name, expected):
        header, cols, rows = read_csv_table(os.path.join(directory, name), name)
        # A replay with nothing to retry has columns but no rows. Without the
        # column line, the file was cut short.
        if not {"program", "edit", "start", "end", "verdict", "compile", "link",
                "runtime", "detail"} <= set(cols):
            raise ValueError(f"mutation: missing columns in {name}")
        meta = parse_header_meta(header, {"invargent", "plan_sha256", "compiler_sha256"}, name)
        if (meta.get("plan_sha256") != digest or
                not re.fullmatch("[a-f0-9]{40}", meta.get("invargent", "")) or
                not re.fullmatch("[a-f0-9]{64}", meta.get("compiler_sha256", ""))):
            raise ValueError(f"mutation: wrong plan or missing provenance in {name}")
        data = indexed(rows, ["verdict", "compile", "link", "runtime"])
        if data.keys() != expected:
            raise ValueError(f"mutation: incomplete or unexpected rows in {name}")
        for k, r in data.items():
            v, c, link, run = (r[f] for f in ("verdict", "compile", "link", "runtime"))
            if v == "accepted":
                valid = (c == "ok" and link == "ok" and
                         run in {"ok", "assertion", "other", "signal", "timeout"}
                         or c == "ok" and link in {"failed", "timeout"} and not run
                         or c in {"failed", "timeout"} and not link and not run)
            else:
                valid = (v in {"search_failure", "value_restriction", "refuted", "undecided",
                               "timeout"} or
                         (v == "tool_error" and k in edits) or
                         (v == "parse_error" and k[1] == "excluded")) and not (c or link or run)
            if not valid:
                raise ValueError(f"mutation: inconsistent stages for {k}")
        return meta, data

    meta, primary = load("results.csv", planned.keys())
    retry_meta, retry = load("annotated.csv", {k for k, r in primary.items()
                                               if r["compile"] == "failed"})
    if retry_meta["compiler_sha256"] != meta["compiler_sha256"]:
        raise ValueError("mutation: compiler changed between runs")
    accepted = {k for k in edits if primary[k]["verdict"] == "accepted"}
    effective = {**primary, **retry}
    ran = {k: effective[k] for k in accepted if effective[k]["runtime"]}
    unlinked = {k for k in accepted if effective[k]["link"] == "failed"}
    unaccounted = sorted(accepted - ran.keys() - unlinked)
    if unaccounted:
        raise ValueError(f"mutation: unaccounted accepted mutant {unaccounted[0]}")

    def match_failure(row):
        return row["runtime"] == "other" and re.fullmatch(
            r'Fatal error: exception Match_failure\("case\.ml", [0-9]+, [0-9]+\)',
            row.get("detail") or "")

    program = "only_guarded_arm"
    original = effective.get((program, "original", "", ""))
    if not original or not match_failure(original):
        raise ValueError(f"mutation: expected Match_failure on the original {program}")
    other = 0
    for k, r in ran.items():
        if r["runtime"] in {"signal", "timeout"}:
            raise ValueError(f"mutation: unreported runtime {r['runtime']} for {k}")
        if r["runtime"] == "other":
            if k[0] != program or not match_failure(r):
                raise ValueError(f"mutation: expected Match_failure in {program}, got {k}")
            other += 1
    if not other:
        raise ValueError(f"mutation: no mutant reproduced the match failure in {program}")
    return {
        "Revision": meta["invargent"][:8],
        "Originals": len(originals),
        "Programs": len({k[0] for k in edits}),
        "Sample": len(edits),
        "Accepted": len(accepted),
        "Timeouts": sum(primary[k]["verdict"] == "timeout" for k in edits),
        "Errors": sum(primary[k]["verdict"] == "tool_error" for k in edits),
        "FirstRun": sum(bool(primary[k]["runtime"]) for k in accepted),
        "Retried": len(ran.keys() & retry.keys()),
        "Unlinked": len(unlinked),
        "Run": len(ran),
        "Tested": sum(int(originals[k[0]]["tests"]) > 0 for k in ran),
        "Assertions": sum(r["runtime"] == "assertion" for r in ran.values()),
        "Other": other,
    }


def _valid_export_stages(compile_s, link_s, runtime_s):
    return (
        compile_s == "ok" and link_s == "ok"
        and runtime_s in {"ok", "assertion", "other", "signal", "timeout"}
        or compile_s == "ok" and link_s in {"failed", "timeout"} and not runtime_s
        or compile_s in {"failed", "timeout"} and not link_s and not runtime_s
    )


def _expected_search_diff(base_row, row):
    b_off, b_sig, b_ml = (
        base_row["off_verdict"], base_row["off_sig_sha256"], base_row["off_ml_sha256"]
    )
    f_off, f_sig, f_ml = (
        row["off_verdict"], row["off_sig_sha256"], row["off_ml_sha256"]
    )
    if b_off == "accepted" and f_off == "accepted":
        if f_sig != b_sig:
            return "sig_changed", "yes"
        if f_ml != b_ml:
            return "ml_only", "yes"
        return "unchanged", "no"
    if b_off != "accepted" and f_off == "accepted":
        return "new_accept", "yes"
    if b_off == "accepted" and f_off != "accepted":
        return "lost", "no"
    if f_off == b_off:
        return "unchanged", "no"
    return "both_failed", "no"


def search_fault_counts(directory, ablation_path):
    """Validate and summarize bench/results/search_faults/."""
    manifest_raw = Path(directory, "manifest.tsv").read_bytes()
    manifest_digest = hashlib.sha256(manifest_raw).hexdigest()
    mreader = csv.DictReader(
        manifest_raw.decode("utf-8").splitlines(), delimiter="\t"
    )
    mcols = ["fault", "category", "file", "patch_sha256", "summary"]
    if mreader.fieldnames != mcols:
        raise ValueError("search_faults: malformed manifest.tsv columns")
    faults = []
    seen_faults = set()
    for row in mreader:
        if None in row or any(row.get(c) is None or not row[c].strip() for c in mcols):
            raise ValueError("search_faults: malformed manifest.tsv row")
        fid = row["fault"]
        if fid in seen_faults or not re.fullmatch("[a-f0-9]{64}", row["patch_sha256"]):
            raise ValueError(f"search_faults: invalid or duplicate fault {fid!r}")
        seen_faults.add(fid)
        faults.append(row)
    if not faults:
        raise ValueError("search_faults: empty manifest.tsv")

    base_path = os.path.join(directory, "baseline.csv")
    base_digest = hashlib.sha256(Path(base_path).read_bytes()).hexdigest()
    base_header, base_cols, base_rows = read_csv_table(base_path, "search_faults/baseline.csv")
    base_req = [
        "program", "tier", "flags", "fixture_sha256",
        "off_verdict", "off_sig_sha256", "off_ml_sha256", "on_verdict",
    ]
    if any(c not in base_cols for c in base_req):
        raise ValueError("search_faults: baseline.csv missing required columns")
    base_meta = parse_header_meta(
        base_header, {"invargent", "compiler_sha256", "main_sha256"}, "search_faults/baseline.csv"
    )
    rev = base_meta.get("invargent", "")
    if (not re.fullmatch("[a-f0-9]{40}", rev)
            or not re.fullmatch("[a-f0-9]{64}", base_meta.get("compiler_sha256", ""))
            or not re.fullmatch("[a-f0-9]{64}", base_meta.get("main_sha256", ""))):
        raise ValueError("search_faults: missing provenance in baseline.csv")
    baseline = index_programs(base_rows, "search_faults/baseline.csv")
    if not baseline:
        raise ValueError("search_faults: empty baseline.csv")
    for prog, r in baseline.items():
        if any(r.get(c) is None for c in base_req):
            raise ValueError(f"search_faults: missing cell in baseline.csv for {prog}")
        if r["tier"] not in TIERS or not re.fullmatch("[a-f0-9]{64}", r["fixture_sha256"]):
            raise ValueError(f"search_faults: invalid baseline metadata for {prog}")
        if r["off_verdict"] not in SEARCH_FAULT_OFF_VERDICTS:
            raise ValueError(f"search_faults: invalid baseline off_verdict for {prog}")
        if r["off_verdict"] == "accepted":
            if (not re.fullmatch("[a-f0-9]{64}", r["off_sig_sha256"])
                    or not re.fullmatch("[a-f0-9]{64}", r["off_ml_sha256"])
                    or r["on_verdict"] not in SEARCH_FAULT_ON_VERDICTS):
                raise ValueError(f"search_faults: invalid accepted baseline row {prog}")
        else:
            if r["off_sig_sha256"] or r["off_ml_sha256"] or r["on_verdict"]:
                raise ValueError(f"search_faults: unexpected digest/verdict on failed baseline {prog}")

    # Separate first row: `other type` cells from ablation.csv rerun with checker on.
    ab_src_raw = Path(ablation_path).read_bytes()
    ab_src_digest = hashlib.sha256(ab_src_raw).hexdigest()
    _, _, ab_src_rows = read_csv_table(ablation_path, "ablation.csv")
    expected_ab_cells = {
        (r["program"], r["strategy"]): (r["tier"], r["flags"], r["fixture_sha256"])
        for r in ab_src_rows
        if r.get("outcome") == "other type"
    }
    if not expected_ab_cells:
        raise ValueError("search_faults: source ablation.csv has no 'other type' rows")

    ab_path = os.path.join(directory, "ablation_other_type.csv")
    ab_header, ab_cols, ab_rows = read_csv_table(ab_path, "search_faults/ablation_other_type.csv")
    ab_req = [
        "program", "tier", "strategy", "flags", "fixture_sha256",
        "default_sig_sha256", "off_verdict", "off_sig_sha256", "off_ml_sha256",
        "sig_differs", "on_verdict", "cli_verdict", "compile", "link", "runtime",
    ]
    if any(c not in ab_cols for c in ab_req):
        raise ValueError("search_faults: ablation_other_type.csv missing required columns")
    ab_meta = parse_header_meta(
        ab_header,
        {"invargent", "compiler_sha256", "main_sha256", "ablation_sha256"},
        "search_faults/ablation_other_type.csv",
    )
    if (ab_meta.get("invargent") != rev
            or ab_meta.get("compiler_sha256") != base_meta["compiler_sha256"]
            or ab_meta.get("main_sha256") != base_meta["main_sha256"]
            or ab_meta.get("ablation_sha256") != ab_src_digest):
        raise ValueError("search_faults: wrong provenance in ablation_other_type.csv")
    seen_ab = set()
    ab_refused = ab_accepted = ab_run = ab_unlinked = ab_assertions = 0
    for r in ab_rows:
        if any(r.get(c) is None for c in ab_req):
            raise ValueError("search_faults: missing cell in ablation_other_type.csv")
        key = (r["program"], r["strategy"])
        if key in seen_ab or key not in expected_ab_cells or r["program"] not in baseline:
            raise ValueError(f"search_faults: invalid or duplicate ablation cell {key}")
        seen_ab.add(key)
        exp_tier, exp_flags, exp_fhash = expected_ab_cells[key]
        if (r["tier"] != exp_tier
                or r["flags"].split() != exp_flags.split()
                or r["fixture_sha256"] != exp_fhash):
            raise ValueError(f"search_faults: ablation cell metadata mismatch for {key}")
        base_row = baseline[r["program"]]
        if (base_row["off_verdict"] != "accepted"
                or r["default_sig_sha256"] != base_row["off_sig_sha256"]):
            raise ValueError(f"search_faults: ablation default_sig_sha256 disagrees with baseline for {key}")
        if (not re.fullmatch("[a-f0-9]{64}", r["default_sig_sha256"])
                or not re.fullmatch("[a-f0-9]{64}", r["off_sig_sha256"])
                or not re.fullmatch("[a-f0-9]{64}", r["off_ml_sha256"])):
            raise ValueError(f"search_faults: invalid ablation digest for {key}")
        recomputed_diff = "yes" if (r["off_verdict"] == "accepted" and r["off_sig_sha256"] != r["default_sig_sha256"]) else "no"
        if (r["off_verdict"] != "accepted" or r["sig_differs"] != recomputed_diff
                or recomputed_diff != "yes"
                or r["on_verdict"] not in SEARCH_FAULT_ON_VERDICTS
                or r["cli_verdict"] not in SEARCH_FAULT_CLI_VERDICTS):
            raise ValueError(f"search_faults: invalid ablation recheck row {key}")
        c, link, run = r["compile"], r["link"], r["runtime"]
        if r["on_verdict"] == "accepted":
            if not _valid_export_stages(c, link, run):
                raise ValueError(f"search_faults: inconsistent ablation stages for {key}")
            if c == "ok" and link == "ok" and run in {"ok", "assertion"}:
                ab_run += 1
                if run == "assertion":
                    ab_assertions += 1
            elif c == "ok" and link == "failed" and not run:
                ab_unlinked += 1
            else:
                raise ValueError(
                    f"search_faults: unreported ablation terminal stage {(c, link, run)} for {key}"
                )
            ab_accepted += 1
        else:
            if c or link or run:
                raise ValueError(f"search_faults: unexpected export stage on refused ablation {key}")
            ab_refused += 1
    if seen_ab != expected_ab_cells.keys():
        raise ValueError("search_faults: ablation_other_type.csv does not cover all 'other type' rows")

    # Seeded-fault matrix (results.csv + annotated.csv).
    res_path = os.path.join(directory, "results.csv")
    res_digest = hashlib.sha256(Path(res_path).read_bytes()).hexdigest()
    res_header, res_cols, res_rows = read_csv_table(res_path, "search_faults/results.csv")
    res_req = [
        "fault", "program", "off_verdict", "off_sig_sha256", "off_ml_sha256",
        "diff_kind", "answer_differs", "on_verdict", "cli_verdict",
        "compile", "link", "runtime",
    ]
    if any(c not in res_cols for c in res_req):
        raise ValueError("search_faults: results.csv missing required columns")
    fault_meta_keys = {f"fault_{f['fault']}" for f in faults}
    res_meta = parse_header_meta(
        res_header,
        {"invargent", "baseline_sha256", "manifest_sha256"} | fault_meta_keys,
        "search_faults/results.csv",
    )
    if (res_meta.get("invargent") != rev
            or res_meta.get("baseline_sha256") != base_digest
            or res_meta.get("manifest_sha256") != manifest_digest):
        raise ValueError("search_faults: wrong provenance in results.csv")
    for f in faults:
        fline = res_meta.get(f"fault_{f['fault']}", "")
        if not re.fullmatch(
            rf"patch_sha256={f['patch_sha256']}, probe_sha256=[a-f0-9]{{64}}, main_sha256=[a-f0-9]{{64}}",
            fline,
        ):
            raise ValueError(f"search_faults: missing or mismatched provenance for {f['fault']}")

    primary = {}
    for r in res_rows:
        if any(r.get(c) is None for c in res_req):
            raise ValueError("search_faults: missing cell in results.csv")
        key = (r["fault"], r["program"])
        if key in primary:
            raise ValueError(f"search_faults: duplicate row {key}")
        primary[key] = r
    expected_keys = {(f["fault"], p) for f in faults for p in baseline}
    if primary.keys() != expected_keys:
        raise ValueError("search_faults: incomplete or unexpected rows in results.csv")

    for key, r in primary.items():
        base_row = baseline[key[1]]
        off_v = r["off_verdict"]
        if off_v not in SEARCH_FAULT_OFF_VERDICTS:
            raise ValueError(f"search_faults: invalid off_verdict {off_v!r} for {key}")
        if off_v == "accepted":
            if (not re.fullmatch("[a-f0-9]{64}", r["off_sig_sha256"])
                    or not re.fullmatch("[a-f0-9]{64}", r["off_ml_sha256"])
                    or r["on_verdict"] not in SEARCH_FAULT_ON_VERDICTS):
                raise ValueError(f"search_faults: invalid accepted row {key}")
        else:
            if r["off_sig_sha256"] or r["off_ml_sha256"] or r["on_verdict"]:
                raise ValueError(f"search_faults: unexpected digest/verdict on failed row {key}")
        exp_kind, exp_diff = _expected_search_diff(base_row, r)
        if r["diff_kind"] != exp_kind or r["answer_differs"] != exp_diff:
            raise ValueError(
                f"search_faults: diff classification mismatch for {key} "
                f"(got {(r['diff_kind'], r['answer_differs'])}, expected {(exp_kind, exp_diff)})"
            )
        c, link, run = r["compile"], r["link"], r["runtime"]
        if exp_diff == "yes":
            if r["cli_verdict"] not in SEARCH_FAULT_CLI_VERDICTS:
                raise ValueError(f"search_faults: invalid cli_verdict for {key}")
            if r["on_verdict"] == "accepted":
                if not _valid_export_stages(c, link, run):
                    raise ValueError(f"search_faults: inconsistent stages for {key}")
            elif c or link or run:
                raise ValueError(f"search_faults: unexpected export stage on refused row {key}")
        else:
            if r["cli_verdict"] or c or link or run:
                raise ValueError(f"search_faults: unexpected export/cli field on unchanged row {key}")

    ann_path = os.path.join(directory, "annotated.csv")
    ann_header, ann_cols, ann_rows = read_csv_table(ann_path, "search_faults/annotated.csv")
    ann_req = ["fault", "program", "on_verdict", "compile", "link", "runtime"]
    if any(c not in ann_cols for c in ann_req):
        raise ValueError("search_faults: annotated.csv missing required columns")
    ann_meta = parse_header_meta(
        ann_header, {"invargent", "results_sha256", "manifest_sha256"}, "search_faults/annotated.csv"
    )
    if (ann_meta.get("invargent") != rev
            or ann_meta.get("results_sha256") != res_digest
            or ann_meta.get("manifest_sha256") != manifest_digest):
        raise ValueError("search_faults: wrong provenance in annotated.csv")
    retry = {}
    for r in ann_rows:
        if any(r.get(c) is None for c in ann_req):
            raise ValueError("search_faults: missing cell in annotated.csv")
        key = (r["fault"], r["program"])
        if key in retry:
            raise ValueError(f"search_faults: duplicate retry row {key}")
        if r["on_verdict"] != "accepted" or not _valid_export_stages(r["compile"], r["link"], r["runtime"]):
            raise ValueError(f"search_faults: invalid retry row {key}")
        retry[key] = r
    expected_retry = {k for k, r in primary.items() if r["compile"] == "failed"}
    if retry.keys() != expected_retry:
        raise ValueError("search_faults: annotated.csv does not match compile failures in results.csv")

    effective = {k: retry.get(k, r) for k, r in primary.items()}
    changed_keys = [k for k, r in primary.items() if r["answer_differs"] == "yes"]
    lost_keys = [k for k, r in primary.items() if r["diff_kind"] == "lost"]
    lost_timeouts = sum(primary[k]["off_verdict"] == "timeout" for k in lost_keys)
    lost_search_fail = sum(primary[k]["off_verdict"] == "search_failure" for k in lost_keys)
    if lost_timeouts + lost_search_fail != len(lost_keys):
        bad = [
            (k, primary[k]["off_verdict"]) for k in lost_keys
            if primary[k]["off_verdict"] not in {"search_failure", "timeout"}
        ]
        raise ValueError(f"search_faults: unreported lost off_verdict(s): {bad[:5]}")
    refuted = sum(primary[k]["on_verdict"] == "refuted" for k in changed_keys)
    undecided = sum(primary[k]["on_verdict"] == "undecided" for k in changed_keys)
    refused = refuted + undecided
    accepted_keys = [k for k in changed_keys if primary[k]["on_verdict"] == "accepted"]
    if refused + len(accepted_keys) != len(changed_keys):
        raise ValueError("search_faults: refused + accepted != changed")

    ran = {}
    unlinked = 0
    for k in accepted_keys:
        eff = effective[k]
        c, link, run = eff["compile"], eff["link"], eff["runtime"]
        if c == "ok" and link == "ok" and run in {"ok", "assertion"}:
            ran[k] = eff
        elif c == "ok" and link == "failed" and not run:
            unlinked += 1
        else:
            raise ValueError(
                f"search_faults: unreported terminal stage {(c, link, run)} for {k}"
            )

    per_fault = []
    for f in faults:
        fid = f["fault"]
        fchanged = [k for k in changed_keys if k[0] == fid]
        flost = [k for k in lost_keys if k[0] == fid]
        frefused = sum(primary[k]["on_verdict"] in {"refuted", "undecided"} for k in fchanged)
        faccepted = [k for k in fchanged if primary[k]["on_verdict"] == "accepted"]
        frun = [k for k in faccepted if k in ran]
        fasrt = sum(ran[k]["runtime"] == "assertion" for k in frun)
        per_fault.append({
            "fault": fid,
            "label": SEARCH_FAULT_LABELS.get(fid, fid),
            "site": os.path.basename(f["file"]),
            "changed": len(fchanged),
            "lost": len(flost),
            "refused": frefused,
            "accepted": len(faccepted),
            "run": len(frun),
            "assertions": fasrt,
        })

    ablation_summary = {
        "Cells": len(ab_rows),
        "Programs": len({r["program"] for r in ab_rows}),
        "Refused": ab_refused,
        "Accepted": ab_accepted,
        "Run": ab_run,
        "Unlinked": ab_unlinked,
        "Assertions": ab_assertions,
    }
    fault_summary = {
        "Revision": rev[:8],
        "Programs": len(baseline),
        "Count": len(faults),
        "Changed": len(changed_keys),
        "ChangedPrograms": len({k[1] for k in changed_keys}),
        "AffectedPrograms": len({k[1] for k in changed_keys} | {k[1] for k in lost_keys}),
        "Lost": len(lost_keys),
        "LostSearchFail": lost_search_fail,
        "LostTimeout": lost_timeouts,
        "ChangedSig": sum(primary[k]["diff_kind"] == "sig_changed" for k in changed_keys),
        "ChangedNew": sum(primary[k]["diff_kind"] == "new_accept" for k in changed_keys),
        "ChangedMlOnly": sum(primary[k]["diff_kind"] == "ml_only" for k in changed_keys),
        "Refused": refused,
        "Refuted": refuted,
        "Undecided": undecided,
        "CliRecovered": sum(
            primary[k]["on_verdict"] in {"refuted", "undecided"}
            and primary[k]["cli_verdict"] in {"accepted_same", "accepted_other"}
            for k in changed_keys
        ),
        "Accepted": len(accepted_keys),
        "Run": len(ran),
        "Retried": len(ran.keys() & retry.keys()),
        "Unlinked": unlinked,
        "Assertions": sum(r["runtime"] == "assertion" for r in ran.values()),
    }
    return ablation_summary, fault_summary, per_fault


def index_programs(rows, label):
    indexed = {}
    for row in rows:
        name = row.get("program")
        if not name or name in indexed:
            raise ValueError(f"{label}: missing or duplicate program {name!r}")
        indexed[name] = row
    return indexed


def invariant_programs(results_dir, accepted):
    label = "invariant_retries.csv"
    try:
        header, _, rows = read_csv_table(os.path.join(results_dir, label), label)
    except FileNotFoundError:
        return TBD
    meta = parse_header_meta(header, {"results_sha256"}, label)
    expected = meta.get("results_sha256") or "<missing>"
    with open(os.path.join(results_dir, "results.csv"), "rb") as f:
        actual = hashlib.sha256(f.read()).hexdigest()
    if expected != actual:
        print(f"gen_numbers.py: {label} is stale. SHA-256 of results.csv:\n"
              f"  expected {expected} from {label}\n"
              f"  actual {actual}\n"
              "With this results.csv in bench/results/ and $scratch set to a fresh directory, run\n"
              '  python3 -B bench/invariant_replay.py "$scratch" > "$scratch/invariant_retries.csv"\n'
              "On success, place the new CSV beside results.csv.", file=sys.stderr)
        return TBD
    if index_programs(rows, label).keys() != {r["program"] for r in accepted}:
        raise ValueError(f"{label}: expected one row per accepted program")
    for row in rows:
        if not re.fullmatch("[0-9]+", row.get("invariant_retries") or ""):
            raise ValueError(f"{label}: invalid retry count for {row['program']}")
    return recorded(rows, "invariant_retries", programs_with)


def matching_table(results_dir, label, results_header, expected, columns, description):
    """Read a table made beside results.csv: one row for each expected row, with the same
    revision and columns. Return its rows by program, or None without a table."""
    try:
        header, _, rows = read_csv_table(os.path.join(results_dir, label), label)
    except FileNotFoundError:
        return None
    meta = parse_header_meta(header, {"programs", "invargent"}, label)
    revision = parse_header_meta(results_header, {"invargent"}, "results.csv").get("invargent")
    if not revision or meta.get("invargent") != revision:
        raise ValueError(f"{label}: measured another compiler revision than results.csv")
    found = index_programs(rows, label)
    if (meta.get("programs") != str(len(rows))
            or found.keys() != {r["program"] for r in expected}):
        raise ValueError(f"{label}: expected one row per {description}")
    for r in expected:
        for column in columns:
            if found[r["program"]].get(column) != r[column]:
                raise ValueError(f"{label}: {column} of {r['program']} differs from results.csv")
    return found


def quantifier_counts(results_dir, results_header, accepted):
    """Count the solver queries that keep a quantifier, and the programs without one."""
    label = "quantified_queries.csv"
    names = ("Queries", "QuantFreeQueries", "QuantFreePrograms")
    counted = matching_table(results_dir, label, results_header, accepted,
                             ("flags", "obligations", "fixture_sha256"), "accepted program")
    if counted is None:
        return dict.fromkeys(names, TBD)
    rows = list(counted.values())
    for row in rows:
        if (any(not re.fullmatch("[0-9]+", row.get(k) or "") for k in ("queries", "quantified"))
                or int(row["quantified"]) > int(row["queries"])):
            raise ValueError(f"{label}: invalid counts for {row['program']}")
    queries, quantified = recorded(rows, "queries"), recorded(rows, "quantified")
    return dict(zip(names, (queries, queries - quantified,
                            sum(int(row["quantified"]) == 0 for row in rows))))


def default_search(results_dir, results_header, rows):
    """Count and name the -auto programs that reach the time limit without -auto."""
    label = "default_search.csv"
    names = ("Timeouts", "TimeoutList")
    expected = [dict(r, flags=" ".join(f for f in r["flags"].split() if f != "-auto"))
                for r in rows if "-auto" in r["flags"].split()]
    found = matching_table(results_dir, label, results_header, expected,
                           ("flags", "fixture_sha256"), "program with -auto")
    if found is None:
        return dict.fromkeys(names, TBD)
    header, _, _ = read_csv_table(os.path.join(results_dir, label), label)
    ours, theirs = limits_header(header, label), limits_header(results_header, "results.csv")
    if (seconds_limit(ours, INFER_LIMIT_RE, "inference", label)
            != seconds_limit(theirs, INFER_LIMIT_RE, "inference")
            or checker_limit(ours, label) != checker_limit(theirs, "results.csv")):
        raise ValueError(f"{label}: other time limits than results.csv")
    timeouts = [name for name, row in sorted(found.items()) if row.get("outcome") == "timeout"]
    for name, row in found.items():
        if name not in timeouts and (row.get("outcome"), row.get("rejection_kind")) != (
                "rejects", "search_failure"):
            raise ValueError(f"{label}: {name} neither fails in the search nor times out")
    return dict(zip(names, (len(timeouts), join_prose(
        [r"\texttt{%s}" % brk(name) for name in timeouts]))))


def query_times(results_dir, results_header, accepted):
    """Give the longest query of the two longest checks, the longest other query, and
    how often each was sent."""
    label = "query_times.csv"
    names = ("SlowestList", "OtherTime", "Repeats")
    timed = matching_table(results_dir, label, results_header, longest_checks(accepted)[:2],
                           ("flags", "fixture_sha256"), "program with one of the two longest checks")
    if timed is None:
        return dict.fromkeys(names, TBD)
    header, _, _ = read_csv_table(os.path.join(results_dir, label), label)
    meta = parse_header_meta(header, {"machine", "repeats"}, label)
    if meta.get("machine") != parse_header_meta(
            results_header, {"machine"}, "results.csv").get("machine"):
        raise ValueError(f"{label}: timed on another machine than results.csv")
    if (checker_limit(limits_header(header, label), label)
            != checker_limit(limits_header(results_header, "results.csv"), "results.csv")):
        raise ValueError(f"{label}: other checker limit than results.csv")
    if not re.fullmatch("[1-9][0-9]*", meta.get("repeats", "")):
        raise ValueError(f"{label}: invalid number of repeats")
    counted = matching_table(results_dir, "quantified_queries.csv", results_header, accepted,
                             (), "accepted program") or timed
    slowest, others = [], []
    for name, row in timed.items():
        cells = (row.get("query_ms") or "").split(" ")
        if (any(not re.fullmatch(r"[0-9]+\.[0-9]", ms) for ms in cells)
                or row.get("queries") != str(len(cells))
                or any(row.get(k) != counted[name].get(k) for k in ("queries", "quantified"))):
            raise ValueError(f"{label}: invalid times for {name}")
        *rest, longest = sorted(map(float, cells))
        slowest.append(r"%.1f\,s in \texttt{%s}" % (longest / 1000, brk(name)))
        others += rest
    return dict(zip(names, (join_prose(slowest), r"%d\,ms" % math.ceil(max(others, default=0)),
                            meta["repeats"])))


# The merge that added the witnesses to the certificate, and its parent.
WITNESS_REVISIONS = {"invargent": "72d7d32c89ab0e1555683e865096d3a5b3026dcb",
                     "before": "c5e7fb8e04b39e29575e1aea4b002eef44744186"}


def witness_counts(csv_path, baseline_path):
    """Count quantified queries before and after the certificate recorded witnesses."""
    label = "witness_queries.csv"
    header, _, rows = read_csv_table(csv_path, label)
    meta = parse_header_meta(header, {"programs", "invargent", "before"}, label)
    if any(meta.get(key) != revision for key, revision in WITNESS_REVISIONS.items()):
        raise ValueError(f"{label}: expected the merge of the witnesses and its parent")
    baseline = index_programs(read_csv_table(baseline_path, "pre_witness.csv")[2],
                              "pre_witness.csv")
    if (index_programs(rows, label).keys() != baseline.keys()
            or meta.get("programs") != str(len(rows))):
        raise ValueError(f"{label}: expected the programs of pre_witness.csv")
    for row in rows:
        for side in ("before", "after"):
            counts = [row.get(f"{k}_{side}") for k in ("queries", "quantified")]
            if row.get(side) == "accepts":
                valid = (all(re.fullmatch("[0-9]+", n or "") for n in counts)
                         and int(counts[1]) <= int(counts[0]))
            else:
                valid = row.get(side) in ("rejects", "timeout") and counts == ["", ""]
            if not valid:
                raise ValueError(f"{label}: invalid {side} cells for {row['program']}")
        if row["before"] == "accepts" != row["after"]:
            raise ValueError(f"{label}: {row['program']} lost its acceptance")
    both = [row for row in rows if row["before"] == "accepts"]
    counts = {"Programs": len(both),
              "Gained": sum(row["after"] == "accepts" for row in rows) - len(both)}
    for side in ("before", "after"):
        quantified = [int(row[f"quantified_{side}"]) for row in both]
        counts["Quantified" + side.title()] = sum(quantified)
        counts["QuantFree" + side.title()] = quantified.count(0)
    return counts


def limits_header(header, label):
    limits = parse_header_meta(header, {"limits"}, label).get("limits")
    if not limits:
        raise ValueError(f"{label}: missing '# limits:' provenance header")
    return limits


def seconds_limit(limits, pattern, name, label="results.csv"):
    matches = pattern.findall(limits)
    if len(matches) != 1:
        raise ValueError(f"{label}: expected one {name} time limit")
    return r"%d\,s" % int(matches[0])


def checker_limit(limits, label):
    matches = re.findall(r"(?:^|, )checker (?:([0-9]+) ms|-check_timeout ([0-9]+))(?= |,|$)",
                         limits)
    if len(matches) != 1:
        raise ValueError(f"{label}: expected one checker time limit")
    ms = int(matches[0][0] or matches[0][1])
    if not ms:
        return "no time limit"
    return (r"%d\,ms" % ms) if ms % 1000 else (r"%d\,s" % (ms // 1000))


def solver_agreement(csv_path):
    """The paper reports complete agreement in this separate, archived run."""
    label = "checker_solvers.csv"
    header, _, rows = read_csv_table(csv_path, label)
    meta = parse_header_meta(header, {"programs", "invargent", "z3", "cvc5"}, label)
    if not rows or meta.get("programs") != str(len(index_programs(rows, label))):
        raise ValueError(f"{label}: incomplete manifest")
    z3 = re.match(r"Z3 version (\d+\.\d+\.\d+)\b", meta.get("z3", ""))
    cvc5 = re.match(r"cvc5 (\d+\.\d+\.\d+)\b", meta.get("cvc5", ""))
    if not z3 or not cvc5 or not re.fullmatch("[a-f0-9]{40}", meta.get("invargent", "")):
        raise ValueError(f"{label}: expected solver versions and compiler revision")
    for row in rows:
        if (row.get("z3") not in ("accepted", "rejected") or row["z3"] != row.get("cvc5")
                or row.get("exceptions") != ""
                or any(row.get(k) != "0" for k in ("disagree", "z3_only", "cvc5_only", "neither"))
                or any(not re.fullmatch("[0-9]+", row.get(k) or "") for k in ("sat", "unsat"))):
            raise ValueError(f"{label}: expected complete agreement for {row['program']}")
    sat, unsat = recorded(rows, "sat"), recorded(rows, "unsat")
    return {
        "Revision": meta["invargent"][:8], "Zthree": z3[1], "Cvc": cvc5[1],
        "Limit": checker_limit(limits_header(header, label), label), "Programs": len(rows),
        "Queried": sum(int(r["sat"]) + int(r["unsat"]) > 0 for r in rows),
        "Queries": sat + unsat, "Sat": sat, "Unsat": unsat,
    }


def round_trip_counts(csv_path):
    """Count the accepted programs that verify against their own interfaces."""
    label = "round_trip.csv"
    header, columns, rows = read_csv_table(csv_path, label)
    read = {"program", "tier", "invargent", "round_trip", "fixture_sha256"}
    if not read <= set(columns):
        raise ValueError(f"{label}: missing columns")
    meta = parse_header_meta(header, {"programs", "invargent"}, label)
    if not re.fullmatch("[0-9a-f]{40}", meta.get("invargent", "")):
        raise ValueError(f"{label}: expected a clean compiler revision")
    if not rows or meta.get("programs") != str(len(index_programs(rows, label))):
        raise ValueError(f"{label}: incomplete manifest")
    outcomes = Counter()
    for row in rows:
        if None in row.values() or not re.fullmatch("[0-9a-f]{64}", row["fixture_sha256"]):
            raise ValueError(f"{label}: incomplete row for {row['program']}")
        verdict, outcome = row["invargent"], row["round_trip"]
        if row["tier"] not in TIERS or verdict not in TABLE_VERDICTS:
            raise ValueError(f"{label}: invalid tier or verdict for {row['program']}")
        if verdict != "accepts":
            valid = outcome == ""
        else:
            valid = outcome == "verified" or outcome in ROUND_TRIP_CLASSES
            outcomes[outcome] += 1
        if not valid:
            raise ValueError(f"{label}: unexpected round_trip {outcome!r} for {row['program']}")
    limit = seconds_limit(limits_header(header, label), VERIFY_LIMIT_RE, "-verify", label)
    accepted, verified = sum(outcomes.values()), outcomes.pop("verified", 0)
    if not accepted:
        raise ValueError(f"{label}: no accepted program")
    # Largest class first, then in the order of ROUND_TRIP_CLASSES.
    classes = sorted(outcomes, key=lambda k: (-outcomes[k], list(ROUND_TRIP_CLASSES).index(k)))
    reasons = join_prose([
        f"{ROUND_TRIP_CLASSES[k].replace('%s', limit)} ({outcomes[k]})" for k in classes])
    return {
        "Revision": meta["invargent"][:8],
        "Verified": f"{verified} of the {accepted}" if classes else f"all {accepted}",
        # A sentence that follows another, so it brings its own space.
        "Failures": f" The other {accepted - verified} fail on {reasons}." if classes else "",
    }


# These set how dead code is treated and what the generated code shows.
OTHER_OPTIONS = {"-full_annot", "-allow_dead_code", "-keep_assert_false"}


def option_counts(rows):
    counts = Counter()
    for r in rows:
        options = {f for f in r["flags"].split() if re.match("-[a-z]", f)} - OTHER_OPTIONS
        if options - {"-auto"}:
            counts["Steered"] += 1
        elif options:
            counts["Auto"] += 1
        elif r["flags"].strip():
            counts["OtherOption"] += 1
    return {kind + "Programs": counts[kind] for kind in ("Steered", "Auto", "OtherOption")}


def search_flags(row):
    """The flags of the search that answered: on an -auto row, the settings that won."""
    flags = row["flags"].split()
    if "-auto" not in flags:
        return flags
    attempt, settings = row.get("auto_attempt") or "", row.get("auto_settings") or ""
    if (row["invargent"] != "accepts" or not re.fullmatch("[1-9][0-9]*", attempt)
            or not settings or (settings == "initial") != (attempt == "1")
            or not re.fullmatch(r"[0-9]+\.[0-9]{3}", row.get("auto_failed_time") or "")):
        raise ValueError(f"results.csv: {row['program']}: -auto without a recorded winner")
    return [f for f in flags if f != "-auto"] + (
        [] if settings == "initial" else settings.split())


def check_auto_rows(rows, ablation_base):
    for r in rows:
        if "-auto" in r["flags"].split():
            ablated = ablation_base.get(r["program"], {}).get("flags")
            if ablated is None or ablated.split() != search_flags(r):
                raise ValueError(f"ablation.csv: {r['program']} ran with {ablated!r}, "
                                 f"but -auto won with {' '.join(search_flags(r))!r}")


def pre_witness_comparison(csv_path, current):
    label = "pre_witness.csv"
    header, _, rows = read_csv_table(csv_path, label)
    baseline = index_programs(rows, label)
    verdicts = {"accepts": {"accepted"}, "checker rejects": {"refuted", "undecided"},
                "rejects": {""}, "timeout": {""}}
    failures = {"search_failure": "search failed", "parse_error": "parse error",
                "value_restriction": "value restriction"}
    comparison = []
    for name, old in sorted(baseline.items()):
        if old.get("checker_verdict") not in verdicts.get(old.get("invargent"), ()):
            raise ValueError(f"{label}: invalid checker verdict for {name}")
        if old["checker_verdict"] != "undecided":
            continue
        if name not in current:
            raise ValueError(f"results.csv: missing formerly undecided program {name}")
        new = current[name]
        outcome = new["invargent"]
        verdict = new.get("checker_verdict")
        if verdict not in verdicts[outcome]:
            raise ValueError(f"results.csv: invalid checker verdict for {name}")
        if not verdict:
            verdict = "timeout" if outcome == "timeout" else failures[rejection_kind(new)]
        for row in (old, new):
            if row.get("flags") is None or not re.fullmatch(
                    "[0-9a-f]{64}", row.get("fixture_sha256") or ""):
                raise ValueError(f"{name}: missing flags or invalid fixture hash")
        changes = []
        if old["fixture_sha256"] != new["fixture_sha256"]:
            changes.append("source")
        if old["flags"].split() != new["flags"].split():
            changes.append("flags")
        comparison.append((name, verdict, ", ".join(changes)))
    if not comparison:
        raise ValueError(f"{label}: no undecided programs")
    return checker_limit(limits_header(header, label), label), comparison


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default=os.path.join(os.path.dirname(__file__), "..", ".."))
    ap.add_argument("--out", default=os.path.dirname(__file__) or ".")
    ap.add_argument(
        "--results-dir",
        help="read the benchmark tables, checker replays and toolchain.txt "
        "from this directory instead of <root>/bench/results, so another box's "
        "output can be checked against the committed numbers.tex and "
        "tables.tex; the generated files still name bench/results as their "
        "source")
    args = ap.parse_args()
    root = args.root

    def path(*parts):
        return os.path.join(root, *parts)

    if args.results_dir == "":
        ap.error("--results-dir must not be empty")
    results_dir = (
        args.results_dir if args.results_dir is not None
        else path("bench", "results")
    )

    try:
        results_header, fieldnames, rows = read_csv_table(
            os.path.join(results_dir, "results.csv"), "results.csv"
        )
    except ValueError as e:
        sys.exit("gen_numbers.py: %s" % e)
    # bench/evaluate.py writes a solver's columns only when the solver is
    # installed. A table without one of them is not the table of the paper.
    missing = [c for s in SOLVERS for c in (s, s + "_time", s + "_model")
               if c not in fieldnames]
    if missing:
        sys.exit("gen_numbers.py: results.csv has no column for %s: rerun "
                 "bench/evaluate.py with every solver installed (bench/setup.sh)"
                 % ", ".join(missing))
    if "rejection_kind" not in fieldnames:
        sys.exit("gen_numbers.py: results.csv has no 'rejection_kind' column: "
                 "rerun bench/evaluate.py to regenerate it")
    try:
        by_name = index_programs(rows, "results.csv")
        has_stats = "checker_time" in fieldnames
        if has_stats != ("obligations" in fieldnames):
            raise ValueError("results.csv: checker_time and obligations must occur together")
        for r in rows:
            outcome = r.get("invargent")
            if outcome not in TABLE_VERDICTS:
                raise ValueError(
                    "%s: unsupported invargent outcome %r (expected one of %s)"
                    % (r.get("program", "?"), outcome,
                       ", ".join(sorted(TABLE_VERDICTS)))
                )
            rejection_kind(r)
            if has_stats:
                elapsed, count = r["checker_time"], r["obligations"]
                if outcome == "accepts" and "-no_check" not in r["flags"].split():
                    if not (re.fullmatch(r"[0-9]+\.[0-9]{3}", elapsed or "")
                            and re.fullmatch(r"[0-9]+", count or "")):
                        raise ValueError(f"{r['program']}: invalid checker_time or obligations")
                elif (elapsed, count) != ("", ""):
                    raise ValueError(f"{r['program']}: unexpected checker_time or obligations")
            if outcome == "accepts" and r.get("expected_type") not in REFERENCE_VERDICTS:
                raise ValueError(
                    "%s: invalid expected_type %r for accepted row (expected one of %s)"
                    % (r.get("program", "?"), r.get("expected_type"),
                       ", ".join(sorted(REFERENCE_VERDICTS)))
                )
        solvers = SOLVERS + optional_golem(
            fieldnames, ("golem", "golem_time", "golem_model"), "results.csv")
    except ValueError as e:
        sys.exit("gen_numbers.py: %s" % e)

    try:
        history = os.path.join(results_dir, "mutation")
        if args.results_dir and not os.path.lexists(history):
            history = path("bench", "results", "mutation")
        mutation = mutation_counts(history)
        entry_solvers, entry_rows, entry_chc_timeout_sec = load_entry_any(
            os.path.join(results_dir, "entry_any.csv")
        )
        ablation_strats, ablation_base, ablation_cells, ablation_timeout_sec, ablation_recheck_passes = load_ablation(
            os.path.join(results_dir, "ablation.csv")
        )
        check_auto_rows(rows, ablation_base)
        faults_dir = os.path.join(results_dir, "search_faults")
        sf_ablation = os.path.join(results_dir, "ablation.csv")
        if args.results_dir and not os.path.lexists(faults_dir):
            faults_dir = path("bench", "results", "search_faults")
            sf_ablation = path("bench", "results", "ablation.csv")
        ablation_other, search_faults, search_fault_rows = search_fault_counts(
            faults_dir, sf_ablation
        )
    except (OSError, ValueError) as e:
        sys.exit("gen_numbers.py: %s" % e)

    toolchain = {}
    with open(os.path.join(results_dir, "toolchain.txt"), encoding="utf-8") as f:
        for line in f:
            if ":" in line:
                k, v = line.split(":", 1)
                toolchain[k.strip()] = v.strip()
    if not re.fullmatch("[0-9a-f]{40}", toolchain.get("invargent", "")):
        sys.exit("gen_numbers.py: toolchain.txt must name a full, clean compiler commit, "
                 "found %r" % toolchain.get("invargent"))

    macros = []

    def define(name, value):
        assert re.fullmatch(r"[A-Za-z]+", name), name
        macros.append((name, str(value)))

    def tier_rows(tier):
        return rows if tier == "all" else [r for r in rows if r["tier"] == tier]

    def accepted(rs):
        return [r for r in rs if r["invargent"] == "accepts"]

    def has_predicates(r):
        return r["predicates"] not in ("", "0")

    def quantified_body(r):
        return r["quantified"] not in ("", "0")

    def chc(rs):
        # The evaluator's rule: a solver runs when the export has a predicate,
        # no existential head and no quantified body.
        return [r for r in accepted(rs) if has_predicates(r)
                and not existential_heads(r) and not quantified_body(r)]

    def solved_by_any(r):
        return any(r[s] == "sat" for s in solvers)

    summary = {}
    for tier in TIERS + ["all"]:
        rs = tier_rows(tier)
        acc = accepted(rs)
        T = tier.capitalize()
        s = summary[tier] = {
            "programs": len(rs),
            "accepted": len(acc),
            "expected": sum(r["expected_type"] == "yes" for r in acc),
            "unannotated": sum(r["annotations"] == "0" for r in acc),
            "checker": sum(r["invargent"] == "checker rejects" for r in rs),
            "rejects": sum(r["invargent"] == "rejects" for r in rs),
            "value_restriction": sum(rejection_kind(r) == "value_restriction" for r in rs),
            "parse_errors": sum(rejection_kind(r) == "parse_error" for r in rs),
            "search_fails": sum(rejection_kind(r) == "search_failure" for r in rs),
            "timeout": sum(r["invargent"] == "timeout" for r in rs),
            "default_flags": sum(not r["flags"].strip() for r in rs),
            "with_predicates": sum(has_predicates(r) for r in acc),
            "exhead": sum(existential_heads(r) for r in acc if has_predicates(r)),
            "quantbody": sum(quantified_body(r) and not existential_heads(r)
                             for r in acc if has_predicates(r)),
            "chc": len(chc(rs)),
            "answer_solves": sum(r["answer_solves"] == "passes" for r in acc if has_predicates(r)),
            "any": sum(solved_by_any(r) for r in chc(rs)),
            "none": sum(not solved_by_any(r) for r in chc(rs)),
            "nothing": sum(r["spacer"] == "nothing to infer" for r in acc),
            "nonumeric": sum(r["spacer"] == "no numeric constraint" for r in acc),
            "existential_types": recorded(acc, "existential_signature"),
            "markers": recorded(acc, "existential_markers", programs_with),
            "hints": recorded(acc, "assertion_hints", programs_with),
            "lines": recorded(rs, "source_lines"),
            "median_time": statistics.median(float(r["infer_time"]) for r in acc),
            "max_time": max(float(r["infer_time"]) for r in acc),
            "over_ten": sum(float(r["infer_time"]) > 10 for r in acc),
            "definitions": recorded(acc, "definitions"),
        }
        for s_name in solvers:
            s[s_name] = sum(r[s_name] == "sat" for r in chc(rs))
            s[s_name + "_model"] = sum(r[s_name + "_model"] == "passes" for r in chc(rs))
        for k, v in s.items():
            name = T + "".join(w.capitalize() for w in k.split("_"))
            define(name, "%.2f" % v if isinstance(v, float) else v)

    cr = [r for r in rows if r["invargent"] == "checker rejects"]
    verdicts = [r.get("checker_verdict") for r in cr]
    complete = all(v in ("refuted", "undecided") for v in verdicts)
    define("CheckerRefuted", verdicts.count("refuted") if complete else TBD)
    define("CheckerUndecided", verdicts.count("undecided") if complete else TBD)
    for name, value in checker_cost(accepted(rows)).items():
        define(name, value)
    try:
        floor, floor_rows = floor_counts(root, results_dir, toolchain.get("invargent"), by_name)
        for name, value in floor.items():
            define("Floor" + name, value)
        cross_host = load_cross_host(
            results_dir,
            toolchain.get("invargent"),
            {
                "results": len(rows),
                "entry_any": len(entry_rows),
                "floor_division": len(floor_rows),
                "ablation": len(ablation_base) + len(ablation_cells),
            },
            rows,
            floor_rows,
        )
        for name, value in cross_host.items():
            define(name, value)
        define("InvariantPrograms", invariant_programs(results_dir, accepted(rows)))
        for name, value in quantifier_counts(results_dir, results_header, accepted(rows)).items():
            define("Checker" + name, value)
        for name, value in default_search(results_dir, results_header, rows).items():
            define("Default" + name, value)
        for name, value in query_times(results_dir, results_header, accepted(rows)).items():
            define("Query" + name, value)
        solver_run = os.path.join(results_dir, "checker_solvers.csv")
        if args.results_dir and not os.path.lexists(solver_run):
            solver_run = path("bench", "results", "checker_solvers.csv")
        for name, value in solver_agreement(solver_run).items():
            define("Solver" + name, value)
        round_trip = os.path.join(results_dir, "round_trip.csv")
        if args.results_dir and not os.path.lexists(round_trip):
            round_trip = path("bench", "results", "round_trip.csv")
        for name, value in round_trip_counts(round_trip).items():
            define("RoundTrip" + name, value)
        baseline = os.path.join(results_dir, "pre_witness.csv")
        if args.results_dir and not os.path.exists(baseline):
            baseline = path("bench", "results", "pre_witness.csv")
        old_limit, comparison = pre_witness_comparison(baseline, by_name)
        define("PreWitnessLimit", old_limit)
        first = index_programs(read_csv_table(baseline, "pre_witness.csv")[2], "pre_witness.csv")
        if not first.keys() <= by_name.keys():
            raise ValueError("results.csv: a program of the first benchmark set is missing")
        define("FirstPrograms", len(first))
        witness_run = os.path.join(results_dir, "witness_queries.csv")
        if args.results_dir and not os.path.lexists(witness_run):
            witness_run = path("bench", "results", "witness_queries.csv")
        for name, value in witness_counts(witness_run, baseline).items():
            define("Witness" + name, value)
        limits = limits_header(results_header, "results.csv")
        define("CurrentCheckerLimit", checker_limit(limits, "results.csv"))
        define("InferLimit", seconds_limit(limits, INFER_LIMIT_RE, "inference"))
        define("ChcLimit", seconds_limit(limits, CHC_LIMIT_RE, "CHC solver"))
    except (OSError, ValueError) as e:
        sys.exit("gen_numbers.py: %s" % e)
    define("PreWitnessUndecided", len(comparison))
    counts = Counter(verdict for _, verdict, _ in comparison)
    outcomes = {"accepted": "acceptance", "refuted": "refutation",
                "undecided": "undecided check", "search failed": "search failure",
                "timeout": "timeout", "parse error": "parse error",
                "value restriction": "value restriction failure"}
    define("PreWitnessOutcomes", join_prose([
        f"{n} {outcomes[v]}{'s' if n != 1 else ''}"
        for v, n in sorted(counts.items())
    ]))
    define("PreWitnessChanged", sum(bool(c) for _, _, c in comparison))
    define("MaxLines", recorded(rows, "source_lines", max))
    for name, count in option_counts(rows).items():
        define(name, count)
    # C2 speaks of the accepted programs of these two tiers.
    claimed_rows = [r for r in rows if r["tier"] in ("dsolve", "gadt")
                    and r["invargent"] == "accepts"]
    define("ClaimHints", recorded(claimed_rows, "assertion_hints", programs_with))
    claimed = option_counts(claimed_rows)
    define("ClaimSteeredPrograms", claimed["SteeredPrograms"])
    define("ClaimAutoPrograms", claimed["AutoPrograms"])
    define("AutoFailedTime", "%.1f" % sum(float(r.get("auto_failed_time") or 0) for r in rows))
    define("AnswerUndecided",
           sum(r["answer_solves"] == "undecided" for r in rows))
    define("AnswerFailsInt", sum(r["answer_solves_int"] == "fails" for r in rows))
    unsolved = sorted(r["program"] for r in chc(rows) if not solved_by_any(r))
    define("UnsolvedList", ", ".join(r"\texttt{%s}" % brk(p) for p in unsolved))
    define("UnsolvedSprint", sum(by_name[p]["tier"] == "sprint" for p in unsolved))
    exheads = sorted(r["program"] for r in accepted(rows) if existential_heads(r))
    define("ExheadList", ", ".join(r"\texttt{%s}" % brk(p) for p in exheads))
    define("ExheadSprint", sum(by_name[p]["tier"] == "sprint" for p in exheads))
    vr_programs = sorted(r["program"] for r in rows if rejection_kind(r) == "value_restriction")
    define("ValueRestrictionList",
           ", ".join(r"\texttt{%s}" % brk(p) for p in vr_programs))
    parse_err_programs = sorted(r["program"] for r in rows if rejection_kind(r) == "parse_error")
    define("ParseErrorList",
           ", ".join(r"\texttt{%s}" % brk(p) for p in parse_err_programs))
    define("ResultsCommit", toolchain["invargent"][:7])
    for name, count in mutation.items():
        define("Mutation" + name, count)
    for name, count in ablation_other.items():
        define("AblationOther" + name, count)
    for name, count in search_faults.items():
        define("SearchFault" + name, count)
    define("ResultsDate", toolchain.get("date", "?")[:10])
    define("ResultsMachine", toolchain.get("machine", "?").split(",", 1)[-1].strip())
    z3_version = re.sub(r"^Z3 version (\S+).*", r"\1", toolchain.get("spacer", "?"))
    eldarica_version = toolchain.get("eldarica", "?").replace("Eldarica v", "")
    golem_version = toolchain.get("golem", TBD).removeprefix("Golem ")
    define("ZthreeVersion", z3_version)
    define("EldaricaVersion", eldarica_version)
    define("GolemVersion", golem_version)
    # The introduction names each solver once. Both Spacer readings count
    # towards the combined total.
    define("HornSolverNames",
           join_prose([SOLVER_PROSE_NAMES[s] for s in solvers if s != "spacer_int"]))
    toolchain_versions = {
        "spacer": f"Z3 {z3_version}",
        "eldarica": f"Eldarica {eldarica_version}",
        "golem": f"Golem {golem_version}",
    }
    define("ToolchainSolverVersions",
           join_prose([toolchain_versions[s] for s in solvers if s != "spacer_int"]))
    # Integer-only CHC solvers (Spacer runs on both readings and is stated
    # separately in sec-eval.tex). Keeping citations and solved counts on the
    # same list prevents a run without Golem from naming or citing it.
    int_only_solvers = [s for s in solvers if s not in ("spacer", "spacer_int")]
    int_cited = [
        r"%s~\cite{%s}" % (SOLVER_PROSE_NAMES[s], SOLVER_CITATIONS[s])
        for s in int_only_solvers
    ]
    int_verb = "uses" if len(int_only_solvers) == 1 else "use"
    define("HornIntSolversSetup",
           f"{join_prose(int_cited)} {int_verb} the integer reading")
    define("HornIntSolversSolved",
           join_prose([f"{SOLVER_PROSE_NAMES[s]} solves {summary['all'][s]}"
                       for s in int_only_solvers]))
    if "golem" not in solvers:
        define("AllGolem", TBD)

    # The DSolve table.
    dsolve = {}
    with open(path("bench", "dsolve.tsv"), encoding="utf-8") as src:
        for line in src:
            if line.startswith("#") or not line.strip():
                continue
            f = line.rstrip("\n").split("\t")
            dsolve[f[1]] = f
    liquid = {}
    with open(path("bench", "liquidhaskell.tsv"), encoding="utf-8") as src:
        for line in src:
            if line.startswith("#") or not line.strip():
                continue
            f = line.rstrip("\n").split("\t")
            liquid[f[0]] = f
    define("MainPrograms", len(MAIN))
    define("MainAccepted", sum(by_name[p]["invargent"] == "accepts" for p in MAIN))
    define("MainAnnotations", sum(int(by_name[p]["annotations"]) for p in MAIN))
    define("MainDmlLines", sum(int(dsolve[p][4]) for p in MAIN))
    define("MainDsolveLines", sum(int(dsolve[p][6]) for p in MAIN))
    define("MainLiquidLines", sum(int(liquid[p][3]) for p in MAIN))
    define("MainLiquidOriginal", sum(int(liquid[p][5]) for p in MAIN))
    define("MainLiquidZero", sum(int(liquid[p][3]) == 0 for p in MAIN))
    define("MainLines", sum(int(dsolve[p][2]) for p in MAIN))
    define("MainUnderOne", sum(float(by_name[p]["infer_time"]) < 1 for p in MAIN))
    define("MainMaxTime", "%.2f" % max(float(by_name[p]["infer_time"]) for p in MAIN))
    accepted_types = [r["expected_type"] for r in accepted(rows)]
    define("AllUnexpected", accepted_types.count("no"))
    define("AllNoTarget", accepted_types.count("no target"))
    define("MainMarkers",
           recorded([by_name[p] for p in MAIN], "existential_markers", programs_with))
    for s_name in solvers:
        define("Main" + s_name.replace("_", "").capitalize(),
               sum(by_name[p][s_name] == "sat" for p in MAIN))

    # Unconstrained-entry CHC experiment (bench/results/entry_any.csv).
    def entry_unsat_some(r):
        return any(r["any_" + s] == "unsat" for s in entry_solvers)

    def entry_unsat_all(r):
        return bool(entry_solvers) and all(r["any_" + s] == "unsat" for s in entry_solvers)

    def entry_sat_checked(r):
        return any(
            r["any_" + s] == "sat" and r["any_" + s + "_model"] == "passes"
            for s in entry_solvers
        )

    def entry_undecided_all(r):
        return all(r["any_" + s] not in ("sat", "unsat") for s in entry_solvers)

    define("EntryAnySolvers", len(entry_solvers))
    define("EntryAnyChcTimeoutSec", entry_chc_timeout_sec)
    define(
        "EntryAnySolverNames",
        join_prose([SOLVER_PROSE_NAMES[s] for s in entry_solvers]),
    )
    for tier in TIERS + ["all"]:
        ts = entry_rows if tier == "all" else [r for r in entry_rows if r["tier"] == tier]
        T = tier.capitalize()
        define("EntryAny%sProblems" % T, len(ts))
        define("EntryAny%sDiffer" % T, sum(r["entries_differ"] == "yes" for r in ts))
        define("EntryAny%sAnswerStops" % T, sum(r["any_expected"] == "unsat" for r in ts))
        define("EntryAny%sUnsatSome" % T, sum(entry_unsat_some(r) for r in ts))
        define("EntryAny%sUnsatAll" % T, sum(entry_unsat_all(r) for r in ts))
        define("EntryAny%sSatChecked" % T, sum(entry_sat_checked(r) for r in ts))
        define("EntryAny%sUndecided" % T, sum(entry_undecided_all(r) for r in ts))

    entry_confirmed = 0
    for r in entry_rows:
        if not entry_unsat_some(r):
            continue
        baseline = {reading_suffix(s) for s in entry_solvers if r[s + "_model"] == "passes"}
        baseline.update(
            suffix for suffix in ("", "_int") if r["answer_solves" + suffix] == "passes"
        )
        entry_confirmed += any(
            r["any_" + s] == "unsat" and reading_suffix(s) in baseline
            for s in entry_solvers
        )
    define("EntryAnyUnsatConfirmed", entry_confirmed)
    define("EntryAnyAnswerSat", sum(r["any_expected"] == "sat" for r in entry_rows))
    define("EntryAnyAnswerNoPrediction", sum(r["any_expected"] == "" for r in entry_rows))
    entry_undecided_progs = sorted(r["program"] for r in entry_rows if entry_undecided_all(r))
    define(
        "EntryAnyUndecidedList",
        ", ".join(r"\texttt{%s}" % brk(p) for p in entry_undecided_progs),
    )
    entry_by_name = {r["program"]: r for r in entry_rows}
    entry_main = [entry_by_name[p] for p in MAIN if p in entry_by_name]
    define("EntryAnyMainProblems", len(entry_main))
    define("EntryAnyMainDiffer", sum(r["entries_differ"] == "yes" for r in entry_main))
    define("EntryAnyMainUnsatAll", sum(entry_unsat_all(r) for r in entry_main))
    solver_sat_parts = []
    for s_name in entry_solvers:
        s_cap = "".join(w.capitalize() for w in s_name.split("_"))
        sat_count = sum(
            r["any_" + s_name] == "sat" and r["any_" + s_name + "_model"] == "passes"
            for r in entry_rows
        )
        define("EntryAnyAll%sSat" % s_cap, sat_count)
        solver_sat_parts.append("%d for %s" % (sat_count, SOLVER_PROSE_NAMES[s_name]))
        define(
            "EntryAnyAll%sUnsat" % s_cap,
            sum(r["any_" + s_name] == "unsat" for r in entry_rows),
        )
        define(
            "EntryAnyAll%sUndecided" % s_cap,
            sum(r["any_" + s_name] not in ("sat", "unsat") for r in entry_rows),
        )
    define("EntryAnySolverSatBreakdown", join_prose(solver_sat_parts))
    if "golem" not in entry_solvers:
        define("EntryAnyAllGolemSat", TBD)
        define("EntryAnyAllGolemUnsat", TBD)
        define("EntryAnyAllGolemUndecided", TBD)

    # Proposal-strategy ablation (bench/results/ablation.csv).
    ab_all_progs = sorted(ablation_base)
    ab_outside = {
        p for p in ab_all_progs if ablation_base[p]["outcome"] in ("timeout", "killed")
    }
    ab_progs = [p for p in ab_all_progs if p not in ab_outside]
    has_no_cycles = any((p, NO_CYCLES_VARIANT) in ablation_cells for p in ab_progs)
    ab_extra = ([NO_CYCLES_VARIANT] if has_no_cycles else []) + ["all"]

    def ab_cell_outcome(p, s):
        cell = ablation_cells.get((p, s))
        return "same" if cell is None else cell["outcome"]

    def ab_changed_cell(p, s):
        return ab_cell_outcome(p, s) not in ("same", "killed")

    def ab_killed_cell(p, s):
        return ab_cell_outcome(p, s) == "killed"

    ab_reached = {
        s: [
            p for p in ab_progs
            if ablation_base[p]["reached"] is None or s in ablation_base[p]["reached"]
        ]
        for s in ablation_strats
    }
    ab_changed = {
        s: [p for p in ab_progs if ab_changed_cell(p, s)]
        for s in ablation_strats + ab_extra
    }
    ab_affected = {
        p for p in ab_progs
        if any(ab_changed_cell(p, s) for s in ablation_strats + ab_extra)
    }
    ab_inconclusive = {
        p for p in ab_progs
        if any(ab_killed_cell(p, s) for s in ablation_strats + ab_extra)
    }
    ab_unneeded = [
        s for s in ablation_strats
        if ab_reached[s] and not ab_changed[s]
        and not any(ab_killed_cell(p, s) for p in ab_progs)
    ]
    ab_unreached = [s for s in ablation_strats if not ab_reached[s]]

    ab_active_cells = {
        k: v for k, v in ablation_cells.items() if k[0] not in ab_outside
    }

    def ab_initial_outcome(cell):
        first = cell["first_outcome"]
        if first == "not run":
            return None
        return first if first else cell["outcome"]

    define("AblationTimeoutSec", ablation_timeout_sec)
    define("AblationRecheckPasses", ablation_recheck_passes)
    define("AblationStrategies", len(ablation_strats))
    define("AblationStrategiesReached", sum(bool(ab_reached[s]) for s in ablation_strats))
    define("AblationStrategiesChanged", sum(bool(ab_changed[s]) for s in ablation_strats))
    define("AblationStrategiesSingle", sum(len(ab_changed[s]) == 1 for s in ablation_strats))
    define("AblationStrategiesUnneeded", len(ab_unneeded))
    define("AblationStrategiesUnreached", len(ab_unreached))
    define("AblationNondefaultCells", len(ab_active_cells))
    define("AblationRecordedNondefaultCells", len(ablation_cells))
    ab_initial_timeout_cells = sum(
        ab_initial_outcome(cell) == "timeout"
        for cell in ab_active_cells.values()
    )
    define("AblationInitialTimeoutCells", ab_initial_timeout_cells)
    ab_timeout_items = sorted(
        (p, s) for (p, s), cell in ab_active_cells.items() if cell["outcome"] == "timeout"
    )
    ab_timeout_cells = len(ab_timeout_items)
    define("AblationTimeoutCells", ab_timeout_cells)
    ab_rechecked_timeout_cells = sum(
        cell["outcome"] == "timeout" and cell["first_outcome"] == "timeout"
        for cell in ab_active_cells.values()
    )
    define("AblationRecheckedTimeoutCells", ab_rechecked_timeout_cells)
    ab_initial_unstable_cells = sum(
        ab_initial_outcome(cell) is not None
        and is_unstable_outcome(ab_initial_outcome(cell))
        for cell in ab_active_cells.values()
    )
    define("AblationInitialUnstableCells", ab_initial_unstable_cells)
    ab_unstable_cells = sum(
        is_unstable_outcome(cell["outcome"]) for cell in ab_active_cells.values()
    )
    define("AblationUnstableCells", ab_unstable_cells)
    if ablation_recheck_passes:
        define(
            "AblationUnstableSummary",
            "the number of initially unstable cells is %d (%d after serial rechecking)"
            % (ab_initial_unstable_cells, ab_unstable_cells),
        )
        define(
            "AblationTimeoutSummary",
            "%d hit the %d\\,s limit initially, and %d of those time out again "
            "when rerun serially one cell at a time. In the recorded table, "
            "%d non-default cells are recorded as timeouts:"
            % (
                ab_initial_timeout_cells,
                ablation_timeout_sec,
                ab_rechecked_timeout_cells,
                ab_timeout_cells,
            ),
        )
        define(
            "AblationTimeoutCaveat",
            "Serial rechecking rules out parallel-load artifacts for the %d "
            "repeated timeouts, though a %d\\,s timeout still cannot distinguish "
            "non-termination from a slow search."
            % (ab_rechecked_timeout_cells, ablation_timeout_sec),
        )
    else:
        define(
            "AblationUnstableSummary",
            "the number of unstable cells is %d" % ab_initial_unstable_cells,
        )
        define(
            "AblationTimeoutSummary",
            "%d are recorded as timeouts (no serial recheck was run):"
            % ab_timeout_cells,
        )
        define(
            "AblationTimeoutCaveat",
            "A %d\\,s timeout still cannot distinguish non-termination from a slow search."
            % ablation_timeout_sec,
        )
    define(
        "AblationKilledCells",
        sum(cell["outcome"] == "killed" for cell in ab_active_cells.values()),
    )

    for tier in TIERS + ["all"]:
        all_t = ab_all_progs if tier == "all" else [
            p for p in ab_all_progs if ablation_base[p]["tier"] == tier
        ]
        ps = [p for p in all_t if p not in ab_outside]
        off_timeout = [p for p in all_t if ablation_base[p]["outcome"] == "timeout"]
        off_killed = [p for p in all_t if ablation_base[p]["outcome"] == "killed"]
        hit = [p for p in ps if p in ab_affected]
        open_ = [p for p in ps if p in ab_inconclusive and p not in ab_affected]
        def_acc = [p for p in all_t if ablation_base[p]["outcome"] == "accepts"]
        all_off_same_acc = [
            p for p in ps
            if ablation_base[p]["outcome"] == "accepts" and ab_cell_outcome(p, "all") == "same"
        ]
        all_off_other_type = [
            p for p in ps
            if ablation_base[p]["outcome"] == "accepts"
            and ab_cell_outcome(p, "all") == "other type"
        ]
        all_off_acc = [
            p for p in ps
            if ablation_base[p]["outcome"] == "accepts"
            and ab_cell_outcome(p, "all") in ("same", "other type")
        ]
        all_off_newly_acc = [
            p for p in ps
            if ablation_base[p]["outcome"] != "accepts"
            and ab_cell_outcome(p, "all") == "accepts"
        ]
        all_off_timeout = [
            p for p in ps if ab_cell_outcome(p, "all") == "timeout"
        ]
        T = tier.capitalize()
        define("Ablation%sPrograms" % T, len(all_t))
        define("Ablation%sDefaultTimeout" % T, len(off_timeout))
        define("Ablation%sDefaultKilled" % T, len(off_killed))
        define("Ablation%sAblated" % T, len(ps))
        define("Ablation%sDefaultAccepted" % T, len(def_acc))
        define("Ablation%sUnchanged" % T, len(ps) - len(hit) - len(open_))
        define("Ablation%sChanged" % T, len(hit))
        define("Ablation%sAllOffAccepted" % T, len(all_off_acc))
        define("Ablation%sAllOffSameAccepted" % T, len(all_off_same_acc))
        define("Ablation%sAllOffOtherType" % T, len(all_off_other_type))
        define("Ablation%sAllOffNewlyAccepted" % T, len(all_off_newly_acc))
        define("Ablation%sAllOffTimeout" % T, len(all_off_timeout))

    ab_main = [p for p in MAIN if p in ablation_base and p not in ab_outside]
    ab_main_changed = [p for p in ab_main if p in ab_affected]
    ab_main_open = [p for p in ab_main if p in ab_inconclusive and p not in ab_affected]
    define("AblationMainPrograms", len(ab_main))
    define("AblationMainUnchanged", len(ab_main) - len(ab_main_changed) - len(ab_main_open))
    define("AblationMainChanged", len(ab_main_changed))
    define(
        "AblationMainChangedList",
        ", ".join(r"\texttt{%s}" % brk(p) for p in sorted(ab_main_changed)),
    )

    abduction_set = set(ABDUCTION_STRATEGIES)
    non_abduction_strats = [s for s in ablation_strats if s not in abduction_set]
    non_abduction_outside_sprint = {
        p for s in non_abduction_strats for p in ab_changed[s]
        if ablation_base[p]["tier"] != "sprint"
    }
    strats_outside_sprint = [
        s for s in ablation_strats
        if any(ablation_base[p]["tier"] != "sprint" for p in ab_changed[s])
    ]
    sprint_only_strats = [
        s for s in ablation_strats
        if ab_changed[s] and all(ablation_base[p]["tier"] == "sprint" for p in ab_changed[s])
    ]
    single_variants = ablation_strats + ([NO_CYCLES_VARIANT] if has_no_cycles else [])
    only_all_off = sorted(
        p for p in ab_progs
        if ab_changed_cell(p, "all")
        and not any(ab_changed_cell(p, s) for s in single_variants)
    )
    define("AblationNonAbductionStrategies", len(non_abduction_strats))
    define("AblationNonAbductionOutsideSprintChanged", len(non_abduction_outside_sprint))
    define("AblationStrategiesOutsideSprint", len(strats_outside_sprint))
    define("AblationSprintOnlyStrategies", len(sprint_only_strats))
    define("AblationOnlyAllOff", len(only_all_off))
    define(
        "AblationOnlyAllOffList",
        ", ".join(r"\texttt{%s}" % brk(p) for p in only_all_off),
    )

    hwb_changed = ab_changed["hidden_witness_bounds"]
    hwb_dsolve = [p for p in hwb_changed if ablation_base[p]["tier"] == "dsolve"]
    define("AblationHwbReached", len(ab_reached["hidden_witness_bounds"]))
    define("AblationHwbChanged", len(hwb_changed))
    define(
        "AblationHwbTimeout",
        sum(ab_cell_outcome(p, "hidden_witness_bounds") == "timeout" for p in ab_progs),
    )
    define("AblationHwbDsolveChanged", len(hwb_dsolve))
    define(
        "AblationHwbDsolveRejects",
        sum(ab_cell_outcome(p, "hidden_witness_bounds") == "rejects" for p in hwb_dsolve),
    )
    define(
        "AblationHwbDsolveTimeout",
        sum(ab_cell_outcome(p, "hidden_witness_bounds") == "timeout" for p in hwb_dsolve),
    )
    define(
        "AblationHwbDsolveOtherType",
        sum(ab_cell_outcome(p, "hidden_witness_bounds") == "other type" for p in hwb_dsolve),
    )

    ff_changed = ab_changed["fixed_for_retry"]
    ff_gadt = [p for p in ff_changed if ablation_base[p]["tier"] == "gadt"]
    define("AblationFixedForReached", len(ab_reached["fixed_for_retry"]))
    define("AblationFixedForChanged", len(ff_changed))
    define("AblationFixedForGadtChanged", len(ff_gadt))
    define(
        "AblationFixedForGadtTimeout",
        sum(ab_cell_outcome(p, "fixed_for_retry") == "timeout" for p in ff_gadt),
    )
    define(
        "AblationFixedForChangedList",
        ", ".join(r"\texttt{%s}" % brk(p) for p in sorted(ff_changed)),
    )

    define("AblationUnsplitReached", len(ab_reached["unsplit_retry"]))
    define("AblationUnsplitChanged", len(ab_changed["unsplit_retry"]))
    define(
        "AblationUnsplitSprintChanged",
        sum(ablation_base[p]["tier"] == "sprint" for p in ab_changed["unsplit_retry"]),
    )
    define("AblationKeepDiscardedReached", len(ab_reached["keep_discarded_retry"]))
    define("AblationKeepDiscardedChanged", len(ab_changed["keep_discarded_retry"]))
    define(
        "AblationKeepDiscardedSprintChanged",
        sum(ablation_base[p]["tier"] == "sprint" for p in ab_changed["keep_discarded_retry"]),
    )
    define("AblationGuardErasureReached", len(ab_reached["guard_erasure"]))
    define("AblationGuardErasureChanged", len(ab_changed["guard_erasure"]))
    define("AblationRecoverCallerReached", len(ab_reached["recover_caller"]))
    define("AblationRecoverCallerChanged", len(ab_changed["recover_caller"]))
    define("AblationCallInputsReached", len(ab_reached["call_inputs"]))
    define("AblationCallInputsChanged", len(ab_changed["call_inputs"]))
    define(
        "AblationNoCyclesTested",
        sum((p, NO_CYCLES_VARIANT) in ablation_cells for p in ab_progs),
    )
    define(
        "AblationNoCyclesChanged",
        len(ab_changed[NO_CYCLES_VARIANT]) if has_no_cycles else 0,
    )
    other_timeout_items = [
        (p, s) for (p, s) in ab_timeout_items
        if s not in ("hidden_witness_bounds", "all")
    ]
    define("AblationOtherTimeoutCells", len(other_timeout_items))
    define(
        "AblationOtherTimeoutList",
        ", ".join(
            r"\texttt{%s} under \texttt{%s}" % (brk(p), brk(s))
            for p, s in other_timeout_items
        ),
    )

    out = args.out
    with open(os.path.join(out, "numbers.tex"), "w", encoding="utf-8") as f:
        f.write("% Generated by gen_numbers.py from bench/results/*.csv. Do not edit.\n")
        for name, value in macros:
            f.write("\\newcommand{\\N%s}{%s}\n" % (name, value))

    def cell(v):
        return {"sat": "sat", "timeout": "t/o", "unknown": "unk.", "": "--"}.get(v, v)

    def time(v):
        return "%.2f" % float(v) if v else "--"

    def table_row(cells):
        return " & ".join(map(str, cells)) + r" \\" + "\n"

    solver_names = [SOLVER_NAMES[s] for s in solvers]
    n_solvers = len(solvers)
    with open(os.path.join(out, "tables.tex"), "w", encoding="utf-8") as f:
        f.write("% Generated by gen_numbers.py from bench/results/{results,pre_witness}.csv. Do not edit.\n")

        f.write("\\newcommand{\\PreWitnessTable}{%\n")
        f.write("\\begin{tabular}{lll}\n\\toprule\n")
        f.write(table_row(["Program", "Current outcome", "Changed inputs"]))
        f.write("\\midrule\n")
        for name, verdict, changes in comparison:
            f.write(table_row([r"\texttt{%s}" % tex(name), verdict, changes or "none"]))
        f.write("\\bottomrule\n\\end{tabular}}\n\n")

        f.write("\\newcommand{\\SearchFaultsTable}{%\n")
        f.write("\\begin{tabular}{llrrrrrr}\n\\toprule\n")
        f.write(table_row(["Fault / configuration", "Site", "Prop.", "Ref.", "Acc.", "Run", "Asrt.", "Lost"]))
        f.write("\\midrule\n")
        f.write(table_row([
            "Ablation \\texttt{other type} (%d cells)" % ablation_other["Cells"],
            "--",
            ablation_other["Cells"],
            ablation_other["Refused"],
            ablation_other["Accepted"],
            ablation_other["Run"],
            ablation_other["Assertions"],
            "--",
        ]))
        f.write("\\midrule\n")
        for fr in search_fault_rows:
            f.write(table_row([
                fr["label"],
                r"\texttt{%s}" % tex(fr["site"]),
                fr["changed"],
                fr["refused"],
                fr["accepted"],
                fr["run"],
                fr["assertions"],
                fr["lost"],
            ]))
        f.write("\\midrule\n")
        f.write(table_row([
            "Seeded faults total (%d)" % search_faults["Count"],
            "",
            search_faults["Changed"],
            search_faults["Refused"],
            search_faults["Accepted"],
            search_faults["Run"],
            search_faults["Assertions"],
            search_faults["Lost"],
        ]))
        f.write("\\bottomrule\n\\end{tabular}}\n\n")

        f.write("\\newcommand{\\SummaryTable}{%\n")
        f.write("\\begin{tabular}{lrrrrrrrrr}\n\\toprule\n")
        f.write("Tier & Programs & Lines & Accepted & Expected type & No annotation"
                " & Checker rejects & Value restr. & Parse err. & Search fails \\\\\n\\midrule\n")
        for tier in TIERS + ["all"]:
            s = summary[tier]
            if tier == "all":
                f.write("\\midrule\n")
            f.write("%s & %d & %s & %d & %d & %d & %d & %d & %d & %d \\\\\n" % (
                TIER_NAMES[tier], s["programs"], s["lines"], s["accepted"], s["expected"],
                s["unannotated"], s["checker"], s["value_restriction"],
                s["parse_errors"], s["search_fails"] + s["timeout"]))
        f.write("\\bottomrule\n\\end{tabular}}\n\n")

        f.write("\\newcommand{\\ChcTable}{%\n")
        f.write("\\begin{tabular}{l%s}\n\\toprule\n" % ("r" * (5 + n_solvers)))
        f.write(table_row(["", "", "", "", "\\multicolumn{%d}{c}{Solved (\\NChcLimit{})}"
                           % n_solvers, "", ""]))
        f.write("\\cmidrule(lr){5-%d}\n" % (4 + n_solvers))
        f.write(table_row(["Tier", "Numeric", "Not CHC", "CHC", *solver_names, "Any", "None"]))
        f.write("\\midrule\n")
        for tier in TIERS + ["all"]:
            s = summary[tier]
            if tier == "all":
                f.write("\\midrule\n")
            f.write(table_row([TIER_NAMES[tier], s["with_predicates"], s["exhead"] + s["quantbody"],
                               s["chc"], *(s[name] for name in solvers), s["any"], s["none"]]))
        f.write("\\bottomrule\n\\end{tabular}}\n\n")

        f.write("\\newcommand{\\DsolveTable}{%\n")
        f.write("\\begin{tabular}{lrrrrrrr%s}\n\\toprule\n" % ("l" * n_solvers))
        f.write(table_row(["", "", "\\multicolumn{5}{c}{Annotation}", "",
                           "\\multicolumn{%d}{c}{CHC solver on the export}" % n_solvers]))
        f.write("\\cmidrule(lr){3-7}\\cmidrule(lr){9-%d}\n" % (8 + n_solvers))
        f.write(table_row(["Program", "Lines", "DML", "DSolve", "LH", "Ref.", "\\tool",
                           "Time (s)", *solver_names]))
        f.write("\\midrule\n")
        for p in MAIN:
            r, d, l = by_name[p], dsolve[p], liquid[p]
            f.write(table_row([
                tex(d[0]), d[2], d[4], d[6], l[3], d[9], r["annotations"], time(r["infer_time"]),
                *(cell(r[s]) for s in solvers)]))
        f.write("\\midrule\n")
        f.write(table_row([
            "Total",
            sum(int(dsolve[p][2]) for p in MAIN),
            sum(int(dsolve[p][4]) for p in MAIN),
            sum(int(dsolve[p][6]) for p in MAIN),
            sum(int(liquid[p][3]) for p in MAIN), "",
            sum(int(by_name[p]["annotations"]) for p in MAIN),
            *([""] * (1 + n_solvers))]))
        f.write("\\bottomrule\n\\end{tabular}}\n\n")

        f.write("\\newcommand{\\FullTable}{%\n")
        if not has_stats:
            f.write("\\pending{The benchmark run predates the Check and Obl. columns.}\n")
        f.write("\\begin{longtable}{p{13em}lllrrrrrr%s}\n\\toprule\n" % ("l" * n_solvers))
        head = table_row(["Program", "Tier", "\\tool", "Exp.", "Ann.", "Time", "Check",
                          "Obl.", "Preds", "Ex.\\,h.", *solver_names]) + "\\midrule\n"
        f.write(head + "\\endfirsthead\n\\toprule\n" + head + "\\endhead\n"
                "\\bottomrule\n\\endfoot\n")
        for r in sorted(rows, key=lambda r: (TIERS.index(r["tier"]), r["program"])):
            acc = r["invargent"] == "accepts"
            kind = rejection_kind(r)
            if kind == "value_restriction":
                row_verdict = "value restr."
            elif kind == "parse_error":
                row_verdict = "parse error"
            else:
                row_verdict = TABLE_VERDICTS[r["invargent"]]
            solver_cells = [cell(r[s]) if r[s] in RAN else "--" for s in solvers]
            f.write(table_row([
                "\\raggedright\\texttt{%s}" % brk(r["program"]), r["tier"], row_verdict,
                r["expected_type"] if acc else "--", r["annotations"],
                time(r["infer_time"]), r.get("checker_time") or "--",
                r.get("obligations") or "--", r["predicates"] or "--",
                r["existential"] or "--", *solver_cells]))
        f.write("\\end{longtable}}\n")


if __name__ == "__main__":
    main()

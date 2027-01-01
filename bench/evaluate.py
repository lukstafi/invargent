#!/usr/bin/env python3
"""Tabulate InvarGenT against CHC solvers on the benchmark set of #17.

For every program in bench/programs.tsv (five tab-separated columns:
program, tier, flags, tags, note; tags are comma-separated from the closed
allowlist {cyclic}, rejecting unknown, empty, padded, or duplicate tags and
malformed row widths):

1. InvarGenT infers the types, the checker of #16 checks them, and the
   constraint is exported as constrained Horn clauses (-horn). Recorded:
   whether the program is accepted, the time, whether the inferred
   signature is the expected one, the basename of the reference .gadti.target
   and the SHA-256 of the bytes read for that verdict, how many type
   annotations the source has, and the SHA-256 of the completed .gadti after
   collapsing whitespace. For a failed or timed-out run, only the exact line
   "InvarGenT: Generated file <program>.gadti" confirms export completion.
   The reference defaults to the program's own target. Only programs in
   ANNOTATED_REFERENCES use a sibling's target, which must exist for an
   accepted program. Manifest notes do not select a target.
   Target comparison reads the printed tokens in .gadti and .gadti.target
   through `signature_tokens`, skipping spacing and ordinary comments and
   normalizing lexer aliases per `LEXER_ALIASES` while keeping doc comments
   and strings verbatim; it does not interpret type equivalences.
2. Each installed CHC solver runs on the exported clauses. Recorded: sat,
   unsat, unknown or timeout, and the time. Programs whose clauses have an
   existential head or a quantified body are not ordinary CHC and are
   recorded as such.
3. A solution a solver returns is checked by InvarGenT (-horn_model), with
   an independent solver process.

Outputs go to bench/results/: results.csv, results.md and toolchain.txt.
Use a trusted directory. Plain open creates absent files, truncates regular
files, follows symlinks and leaves FIFOs, devices, descriptor paths and
other special files to the OS, where opening them can block or fail.
Every result CSV records run provenance in leading `# key: value` lines
(`date`, `invargent`, `compiler_sha256`, `profile`, `ocaml`, `z3`, `box`, `machine`,
solver versions where applicable, and run limits or ablation flags) and
per-row `flags` and `fixture_sha256` (the SHA-256 of the input `.gadt`
bytes).

For results.csv, a successful run with checking enabled must emit exactly
one unindented -time summary matching CHECKER_TIMING in the initial
compiler's joined stdout and stderr. Older compilers omit the parenthesized
quantified count. Only the obligation count and elapsed seconds enter the
table. We ignore per-item times, both query counts and later Horn checks.
Other outcomes leave both fields blank.

A row of the manifest with `-auto` runs under it here and in --round-trip. A
success must print one `AUTO_SETTINGS` line, whose settings and attempt number
go to `auto_settings` ("initial" when attempt 1 wins) and `auto_attempt`. A
run with -time also prints one `AUTO_ATTEMPT` line per attempt, and
`auto_failed_time` adds the seconds of all but the last. `infer_time` covers
every attempt, and `checker_time` the winning one alone. The runs that follow
on the same program use the settings that won. The ablation needs one search
per program, so it takes the settings from bench/auto_settings.tsv
(`one_search`), and its `flags` column holds them.

The CSV records a checker verdict on success with checking enabled. A negative
status means a signal killed the process. On the initial compiler run it records
`invargent = "killed"` with `detail = "signal N"`, leaving `checker_verdict`,
`rejection_kind`, and `budget_hints` blank regardless of prior output. On a Horn
answer or model check it raises a tool error. On a positive nonzero exit from
the initial compiler run or a Horn answer or model check,
the checker verdict reader scans only unindented "Checker:" lines in stdout
and stderr. It looks first for
"Checker: [refuted]" and "Checker: [undecided]" headlines. Otherwise it uses
the last "Checker:" line, skipping the exact `-time` summary, so that a
failure after verbose progress supplies the diagnostic. It accepts only the
legacy headlines in `legacy_checker_verdict` and the grouped headline
"Checker: N obligations fail:" (a rejection with a blank verdict).
Any other selected headline is a tool error. The CLI prints those errors
and exits before writing tables. A Horn check tool error also stops work on
that fixture, including retries for missing exports. Hint lines and
obligation bodies supply no checker verdict.

For non-checker rejections (`invargent == "rejects"`), `detail` keeps the
last non-empty diagnostic
line before any trailing hint line (`Perhaps`, `To allow`, `To skip`,
skipping `Strategies reached:` lines), capped at 160 characters;
`budget_hints` records the emitted budget-limit parameters (see below);
and `rejection_kind` classifies the full compiler output before `detail`
is truncated to 160 characters: `value_restriction`
for exact full-line matches of the value-restriction templates in
`src/Terms.ml` (the two of `rec_value_error`, `non_value_generalized_msg`),
`parse_error` for a line equal to "Syntax error" or starting with
"Syntax error: " or "Lexer error: " (`src/InvarGenT.ml`, `src/Parser.mly`,
`src/Lexer.mll`), and `search_failure` for all other non-checker refusals.
Other outcomes (`accepts`, `checker rejects`, `timeout`, `killed`) leave
`rejection_kind` blank. Free-text `note` cells, non-`rejects` outputs, and
other `Report_toplevel` messages are deliberately not classified as
`value_restriction` or `parse_error`. The source metrics count nonblank
lines and, outside nested comments (including `(**` doc comments) and
strings, the tokens efunction, ematch, eif, assert num, assert type, and
definition type annotations. A definition annotation is a `let` token
(not preceded by `external`, and split from a leading integer literal as
in the lexer) followed by one or more pattern or parameter tokens and `:`
before `=`, at toplevel or on a local `let rec`. The manifest tier check accepts only the closed tier allowlist
(`dsolve`, `gadt`, `sprint`), fails closed on unknown tiers or missing
fixtures across all tiers, and requires zero definition annotations on
every `dsolve` and `gadt` row while leaving `sprint` rows unrestricted.
The signature metrics read only top-level val blocks of the generated
.gadti, with indented continuation lines, and recognise the printed ∃.
These scans do not parse terms, types, expression bodies after `=`, or
target signatures.

With --ablation, the script instead runs InvarGenT alone with each proposal
strategy switched off in turn (-disable), with `-no_cycles` on programs
tagged `cyclic` or reaching a cyclic strategy (all programs under
`--ablation-full`), and with `-disable all`, writing ablation.csv and
ablation.md: per strategy, the programs whose verdict or inferred type
changes, and per program, the strategies it needs. Each non-checker
rejecting row of results.csv, export_only.csv, and ablation.csv records
the compiler's emitted budget-limit hints in a comma-separated
`budget_hints` column (in emission order, deduplicated; blank for other
outcomes or when no budget hint was printed).
The hint scanner reads only lines whose stripped text begins `Perhaps increase`
matching `Perhaps increase the -<param> parameter.` (or `... or try one of the
options: ....`) against the closed allowlist of `InvarGenT.ml`'s eight
budget parameters (`-term_abduction_timeout`, `-term_abduction_fail`,
`-num_abduction_timeout`, `-num_abduction_candidates`, `-num_search_rows`,
`-guard_abduction_work`, `-num_abduction_fail`, `-iterations_timeout`),
failing closed on any other `Perhaps increase` line for the checkout's own
compiler. With `--compiler`, it skips unrecognized `Perhaps increase` lines
so a comparison against another revision still writes the CSV. It deliberately
ignores non-budget hints (`To allow`, `To skip`, `Perhaps some`),
diagnostic bodies (including mid-line text), and `Strategies reached:` lines.

With --ablation-single-pass, the script runs the same default pass and
per-strategy / `-no_cycles` / `-disable all` passes once in parallel without
the serial retry pass on differing cells. It writes `ablation_single_pass.csv`
(with `signature_sha256` and `# ablation_mode: single-pass`, or
`single-pass-full` with `--ablation-full`) and writes no `ablation.md`. Both
`--recheck` and `--ablation-render` refuse single-pass provenance headers so
its output cannot pass for a rechecked evaluation. Use `bench/compare.py
--ablation` to compare two single-pass runs.

With --reached-only, the script runs only the default run of each selected
program with `-no_check -no_verif -no_ml -reached`, prints per-strategy
reached counts to stderr, and writes reached.csv (program, tier, verdict,
time, sorted reached strategies, normalized signature SHA-256, detail, flags,
fixture SHA-256, tags) to `--out` without running the per-strategy or
`-disable all` / `-no_cycles` ablation cells. Use bench/compare.py to diff
two reached.csv runs.

With --export-only, --ablation-single-pass or --reached-only, --compiler
selects an existing executable and skips the build. The CSV records its
SHA-256 and marks its source revision and OCaml version as unknown.
In reached and single-pass runs, that executable lists strategies and
runs every inference pass. In all three modes, an option error from a
supplied compiler stops the run before it writes a table. On a positive exit
status with blank stdout, the check reads only complete stderr lines in
OCaml Arg's unknown-option, missing-argument and wrong-argument forms
(`CLI_OPTION_ERROR`). It ignores lookalikes in program output and other
diagnostic formats.

With --recheck, the script verifies ablation.csv before running any
program or writing any file. It requires the already-built compiler binary,
reads only the leading `#` header lines and CSV rows of ablation.csv (never
trusting ablation.md for verification), rejects duplicate or malformed CSV
columns and rows, verifies `compiler_sha256` before executing the binary,
and fails closed if any required provenance field is missing, duplicated,
or differs from the live checkout: `invargent` (less the mark that `--no-build`
leaves on it, since the digest names the binary), `compiler_sha256`, `profile`, `box`
(comparing names with any trailing `.local` stripped), `strategies`,
`ablation_flags`, `ablation_mode`, `limit`, and every recorded program's
normalized `flags` and `tags` in bench/programs.tsv (with `-auto` replaced
from bench/auto_settings.tsv) and `fixture_sha256` in examples/. It does not require `date`, `ocaml`, `z3`, `machine`, or
`load average` to match (ablation runs with `-no_check`). Legacy
ablation.csv files without these provenance fields are refused.
The `first_outcome` column and leading `# recheck ...:` lines must occur
together. Each recheck appends a line starting with
``# recheck (`--recheck`): [preserves first_outcome] ``. Only the first pass
may lack that prefix. The rest of each recheck line is ignored.
For each rerun, `first_outcome` keeps the earliest recorded verdict (or `not run` for
a cell added after the default recovered) and `outcome` holds the latest one.
Intermediate verdicts are not recorded.
Rechecking requires an existing ablation.csv. It truncates regular output
files and creates ablation.md if absent. Use a trusted output directory.
Plain open follows symlinks and leaves FIFOs, devices, descriptor paths and
other special files to the OS, where opening them can block or fail.

Only the Python standard library is needed. Every tool-capturing subprocess
call reads raw bytes and decodes them as UTF-8 with `backslashreplace` and
normalized LF newlines through `decode_output`, independent of locale, on
both normal and timeout paths; `run_split` encodes `str` `stdin` as UTF-8.
`invargent_rev` inspects `git status --porcelain --untracked-files=normal`
over `dune`, `dune-project`, `src`, `bench`, and `examples` (excluding
`bench/results`, the default output directory, plus the active `--out`
mode's own generated output filenames when `--out` lies inside the checkout)
as raw bytes so non-UTF-8 filenames do not fail, uncommitted edits in
compiler, harness, or corpus inputs mark the revision dirty, and a non-zero
exit fails closed; edits inside `bench/results` or outside those paths (such
as `doc/` or `jca/`) do not. Outside a Git checkout, or in a subdirectory of
another repository, it records `unknown` with no dirty flag, and `--recheck`
refuses that revision. Every output text file is written as UTF-8,
while tracked input and artifact readers stay strict UTF-8.

With --round-trip, the script infers each program's interface in a fresh
directory and, when the program is accepted, reads that interface back with
`-verify`. It writes round_trip.csv: `invargent` and `infer_time` for the
first run, `round_trip` and `time` for the second. `round_trip` is `verified`
or one of ROUND_TRIP_FAILURES, and stays blank on a program the first run does
not accept. A failure is read from whole lines of the compiler's output: the
checker's verdict first, then the first line of a form listed in
ROUND_TRIP_LINES, which `detail` quotes. Any other failure is `other`, with
`detail` as in results.csv. The `programs` header counts the manifest, so a
reader can tell a selection or a truncated table from a whole one. On an
`-auto` row, `-verify` runs under the settings that the first run printed in
its `InvarGenT: Auto settings:` line. An interface that `-verify` changed and
a checker that reached no verdict are tool errors.

With --export-only, the script runs the manifest's compiler command once
per program and writes export_only.csv. The typing checker runs as usual. Any
published .smt2 file is validated against the content check regardless of
exit status (exit 0, non-zero exit, or timeout); a file that fails it is a
tool error and ends evaluation with exit 1 before writing tables. On a
successful compiler run, horn_export records `yes` when the exported .smt2
file exists and passes the content check, or `missing` when no file was
published; non-zero exits and timeouts with no export (or a valid export)
leave horn_export and the count cells blank. The content check requires
valid UTF-8, a leading `;` comment block with exactly one `; Clauses:`,
`; Existential heads:`, and `; Quantified bodies:` line, and a final
`\n(check-sat)` line after stripping trailing whitespace. Counts come only
from that leading comment block (`; pre_`, `; inv_`, `; post_` lines for
predicates). For an older compiler, explicit legacy checker headlines
supply the verdict. The mode neither parses nor solves SMT-LIB assertions,
and skips the answer and model checks.

With --entry any the script compares two starting points instead. Each
ordinary CHC problem is exported a second time with -horn_entry any, which
asks for safety on every input, and the same solvers run on it. The
verdicts are set beside those of the default export and beside InvarGenT's
own answer, and go to entry_any.csv and entry_any.md; the files of the
default run are left alone. The comparison reads the InvarGenT Horn
export's header and SMT-LIB S-expressions, top-level `val` signatures for
display, and checker diagnostics for the answer cross-check. The default
and `any` exports are compared clause by clause through `clauses_of`,
whose docstring states what it normalizes and what it leaves alone. If the
comparison encounters malformed syntax, a malformed binder list, or
nesting beyond Python's recursion limit, `entry_any` records the failure
in `any_export_note` and leaves `entries_differ` blank. Solver checks
still run on the export. The comparison displays root preconditions only
for names with a single signature. A passing `any`
check predicts sat. Only a passing default check and reported failures
at entry obligations predict unsat. Each published export must pass the same leading-header and final
`(check-sat)` content check; a file that fails it is a tool error. A
completed run that leaves no `any` export gets one retry, and a timed-out
run with no export is recorded without retrying.
The comparison uses the solver's verdict line and checks models through
`-horn_model`. It does not infer predictions from source annotations, parse
arbitrary SMT-LIB beyond those S-expression binding forms, or validate an
unsat certificate.

With --entry-any-render, the script rebuilds entry_any.md from the
entry_any.csv in --out without invoking InvarGenT or any CHC solver. It
reads only the leading `#` provenance header and CSV rows of entry_any.csv,
requires a non-empty provenance header and complete `<solver>`/`any_<solver>`
column pairs for at least one known solver, preserves the recorded solver
provenance verbatim, reads the optional `clause_comparison` provenance
marker (`alpha-normalized` selects the "entry clauses change" label and
caption; absent or `raw` retains "export text differs" for older CSVs; any
duplicate or unknown value fails closed), decodes per-reading diagnostic
lists from `any_answer_stops_at_json` and `any_answer_stops_at_int_json`
(failing closed on duplicate or malformed CSV columns/rows, partial `*_json`
schemas, malformed JSON, or non-empty text without matching JSON, and
falling back to bracket-aware `"; "` splitting only on legacy CSVs lacking
both `*_json` columns), and recomputes `any_expected` and `any_expected_int`
from those structured diagnostics. Near-cap reporting reads only the
Horn answer and model check cap in the `limits` header and the four
answer-check time columns. It does not infer times from checker diagnostics
or classify runs against the main compiler, checker or solver limits.
Rendering does not re-verify solver models, consult programs.tsv, or rewrite
entry_any.csv.
In either report mode, only `yes` and `no` in `entries_differ` record a
comparison. Each tier and the total count rows without a comparison.
The list of uncompared exports takes program names and optional
`any_export_note` text from those rows. Notes are displayed without
interpreting them as comparison results.
"""
import argparse
import concurrent.futures
import csv
import datetime
import hashlib
import itertools
import json
import math
import os
import platform
import re
import shlex
import shutil
import stat
import subprocess
import sys
import tempfile
import time
from decimal import Decimal, InvalidOperation
from pathlib import Path

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EXAMPLES = os.path.join(ROOT, "examples")
DEV_EXE = os.path.join(ROOT, "_build", "default", "src", "Main.exe")
# The compiler the tables measure. A dev build checks the order of every numeric
# row (#1139). In a directory of its own, this one survives a plain `dune build`
# between two steps of a run.
MEASURED_PROFILE = "release"
MEASURED_BUILD_DIR = os.path.join(ROOT, "_build", MEASURED_PROFILE)
EXE = os.path.join(MEASURED_BUILD_DIR, "default", "src", "Main.exe")
STRATEGY_LIST_TIMEOUT_S = 30
# Matches the limit that CI gives the test suite, so the resource limit decides each
# obligation across machines while still bounding runaway queries.
DEFAULT_CHECK_TIMEOUT_MS = 60000


def effective_check_timeout(args):
    """Configured -check_timeout value in ms for checker-running modes."""
    timeout = getattr(args, "check_timeout", None)
    return DEFAULT_CHECK_TIMEOUT_MS if timeout is None else timeout


def effective_answer_timeout(args):
    """Wall-clock seconds for a Horn answer or model check invocation."""
    timeout = getattr(args, "answer_timeout", None)
    if timeout is not None:
        return timeout
    tactic_ms = effective_check_timeout(args) or DEFAULT_CHECK_TIMEOUT_MS
    # Budget for four reported failures, each with up to three tactics.
    return args.infer_timeout + 12 * tactic_ms / 1000


def checker_timeout_flags(args):
    return ["-check_timeout", str(effective_check_timeout(args))]


def checked_invargent_cmd(binary, mode_args, flags, gadt, args, trailing_flags=()):
    """Build the argv for a checker-running `invargent` invocation.

    `trailing_flags` go after the checker timeout, just before the input.
    """
    return ([binary, "-no_verif", "-no_ml"] + list(mode_args)
            + list(flags) + checker_timeout_flags(args) + list(trailing_flags) + [gadt])


def format_checker_limit(timeout_ms):
    """Format the configured -check_timeout value for the `limits` header.

    >>> format_checker_limit(60000)
    'checker -check_timeout 60000 (60 s)'
    >>> format_checker_limit(1500)
    'checker -check_timeout 1500 ms'
    >>> format_checker_limit(0)
    'checker -check_timeout 0 (resource limit alone)'
    """
    if timeout_ms == 0:
        return "checker -check_timeout 0 (resource limit alone)"
    if timeout_ms % 1000 == 0:
        return "checker -check_timeout %d (%d s)" % (timeout_ms, timeout_ms // 1000)
    return "checker -check_timeout %d ms" % timeout_ms


def limits_line(args, *, include_chc=True):
    parts = [
        "InvarGenT %d s per program" % args.infer_timeout,
        format_checker_limit(effective_check_timeout(args)),
    ]
    if getattr(args, "round_trip", False):
        parts.append("-verify %d s per program" % args.verify_timeout)
    if include_chc:
        answer_seconds = f"{effective_answer_timeout(args):.3f}".rstrip("0").rstrip(".")
        parts.append("Horn answer and model checks %s s per run" % answer_seconds)
        parts.append("each CHC solver %d s" % args.chc_timeout)
    return "limits: " + ", ".join(parts)


def decode_output(data):
    r"""A tool's captured bytes as text, by the one rule every path uses.

    The bytes are decoded as UTF-8 whatever the locale. A byte outside valid
    UTF-8 becomes a `\xNN` escape, so output cut mid-character by a timeout
    still decodes. Line endings translate as text mode does. `None`, a stream
    left unread on timeout, becomes the empty string.

    >>> decode_output("t10 → t10\r\n".encode("utf-8"))
    't10 → t10\n'
    >>> decode_output("t10 →".encode("utf-8")[:-1])
    't10 \\xe2\\x86'
    >>> decode_output(None)
    ''
    """
    text = (data or b"").decode("utf-8", errors="backslashreplace")
    return text.replace("\r\n", "\n").replace("\r", "\n")


def time_limit(raw, number=float, kind="finite number"):
    """An option's value as a positive number of seconds.

    A limit that is not positive stops every run at once, and each would be
    recorded as a real timeout.
    """
    try:
        value = number(raw)
    except ValueError:
        value = math.nan
    if not 0 < value < math.inf:
        raise argparse.ArgumentTypeError(f"not a positive {kind} of seconds: {raw!r}")
    return value


def whole_time_limit(raw):
    """`time_limit` for a limit that a table's header records as an integer."""
    return time_limit(raw, int, "whole number")


def run_split(cmd, timeout, cwd=None, stdin=None):
    """Run a command; return (status, stdout, stderr, seconds). The status
    is the exit code, or None on a timeout."""
    start = time.monotonic()
    data = None if stdin is None else stdin.encode("utf-8")
    try:
        p = subprocess.run(cmd, cwd=cwd, input=data, capture_output=True,
                           timeout=timeout)
        status, out, err = p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired as e:
        status, out, err = None, e.stdout, e.stderr
    return status, decode_output(out), decode_output(err), time.monotonic() - start


def join_output(out, err):
    """Join stdout and then stderr, preserving stream line boundaries.

    >>> join_output("a", "b\\n")
    'a\\nb\\n'
    >>> join_output("", "b")
    'b'
    """
    if out and err and not out.endswith("\n"):
        out += "\n"
    return out + err


def run(cmd, timeout, cwd=None, stdin=None):
    """Return (status, joined output, seconds), preserving stream line boundaries."""
    status, out, err, secs = run_split(cmd, timeout, cwd=cwd, stdin=stdin)
    return status, join_output(out, err), secs


def first_line(cmd):
    try:
        out = subprocess.run(cmd, capture_output=True, timeout=30)
        text = decode_output(out.stdout or out.stderr).strip()
        return text.splitlines()[0] if text else "?"
    except (OSError, subprocess.TimeoutExpired):
        return "not installed"


def z3_version(line):
    """A `z3 --version` line without the build hash, which only some builds of a release print."""
    return re.sub(r" - build hashcode [0-9a-f]{40}\Z", "", line)


def file_sha256(path):
    """SHA-256 hex digest of a file's raw bytes."""
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def read_text(path, *, newline=None):
    """Read a UTF-8 text file and close its handle."""
    with open(path, encoding="utf-8", newline=newline) as f:
        return f.read()


def read_fixture(name):
    """Read raw bytes and SHA-256 hex digest of examples/<name>.gadt once."""
    with open(os.path.join(EXAMPLES, name + ".gadt"), "rb") as f:
        data = f.read()
    return data, hashlib.sha256(data).hexdigest()


def fixture_sha256(name):
    return read_fixture(name)[1]


def current_box():
    return platform.node() or "?"


def normalize_box(name):
    """Strip a trailing `.local` suffix that macOS mDNS can add or drop."""
    name = name.strip()
    return name[:-6] if name.endswith(".local") else name


def normalize_flags(flags):
    return " ".join(flags.split())


KNOWN_TIERS = frozenset({"dsolve", "gadt", "sprint"})
UNANNOTATED_TIERS = frozenset({"dsolve", "gadt"})
KNOWN_TAGS = frozenset({"cyclic"})
ANNOTATED_REFERENCES = {
    "liquid_simplex_step_3": "liquid_simplex_step_3_annotated",
    "non_pointwise_fd_comp_harder": "non_pointwise_fd_comp_harder_annotated",
}


def parse_tags(raw, *, program="?"):
    """Parse a comma-separated tag cell from bench/programs.tsv (fail closed)."""
    if not raw:
        return frozenset()
    tags = set()
    for part in raw.split(","):
        if not part or part != part.strip():
            raise ValueError("%s: malformed tag list %r" % (program, raw))
        if part not in KNOWN_TAGS:
            raise ValueError("%s: unknown tag %r" % (program, part))
        if part in tags:
            raise ValueError("%s: duplicate tag %r" % (program, part))
        tags.add(part)
    return frozenset(tags)


def normalize_tags(raw, *, program="?"):
    return ",".join(sorted(parse_tags(raw, program=program)))


def load_programs(path=None):
    """Read bench/programs.tsv into a list of [program, tier, flags, tags, note]."""
    if path is None:
        path = os.path.join(ROOT, "bench", "programs.tsv")
    rows = []
    with open(path, encoding="utf-8") as f:
        for lineno, line in enumerate(f, 1):
            if not line.startswith("#") and line.strip():
                parts = line.rstrip("\r\n").split("\t")
                if len(parts) != 5 or not parts[0]:
                    raise ValueError("%s:%d: expected five tab-separated columns"
                                     % (path, lineno))
                parse_tags(parts[3], program=parts[0])
                rows.append(parts)
    return rows


def settle_flags(flags, settings):
    """Replace -auto in a flag list by the settings that won."""
    return ([flag for flag in flags if flag != "-auto"]
            + ([] if settings == "initial" else settings.split()))


def winning_flags(row):
    """The flags of the one search that answered a row of results.csv."""
    flags = row["flags"].split()
    if "-auto" not in flags:
        return flags
    if not row.get("auto_settings"):
        raise ValueError("%s: -auto without recorded winning settings" % row["program"])
    return settle_flags(flags, row["auto_settings"])


def load_auto_settings(path=None):
    """Read bench/auto_settings.tsv into {program: (attempt, settings)}.

    `CheckProgramFlags` checks the table against the manifest and the suite.
    """
    if path is None:
        path = os.path.join(ROOT, "bench", "auto_settings.tsv")
    table = {}
    for line in read_text(path).splitlines():
        if line.strip() and not line.startswith("#"):
            program, attempt, settings = line.split("\t")
            if program in table:
                raise ValueError("%s: duplicate program %r" % (path, program))
            table[program] = (attempt, normalize_flags(settings))
    return table


def one_search(rows):
    """Replace -auto in manifest rows by the settings recorded as winning.

    With -auto, switching a strategy off or editing the program can move the
    answer to another attempt, so a study that varies either fixes the search.
    """
    if not any("-auto" in row[2].split() for row in rows):
        return rows
    table = load_auto_settings()
    settled = []
    for row in rows:
        flags = row[2].split()
        if "-auto" in flags:
            if row[0] not in table:
                raise ValueError("%s: no entry in bench/auto_settings.tsv" % row[0])
            row = [*row[:2], " ".join(settle_flags(flags, table[row[0]][1])), *row[3:]]
        settled.append(row)
    return settled


def check_auto_winners(results):
    """Refuse a results.csv whose -auto rows did not win as recorded.

    The ablation and the other studies would then measure another search.
    """
    table = load_auto_settings()
    for row in read_csv_with_header(results, strict=True)[2]:
        if "-auto" in row["flags"].split():
            won = row["auto_attempt"], row["auto_settings"]
            if won != table.get(row["program"]):
                raise ValueError("%s: -auto won with %r, but bench/auto_settings.tsv has %r"
                                 % (row["program"], won, table.get(row["program"])))


def select_programs(all_rows, programs=None, tiers=None):
    """Filter manifest rows by requested programs and tiers, failing closed on
    unknown program names or an empty selection."""
    programs = list(programs or [])
    tiers = list(tiers or [])
    known_programs = {fields[0] for fields in all_rows}
    unknown_programs = list(dict.fromkeys(p for p in programs if p not in known_programs))
    if unknown_programs:
        raise ValueError(
            "unknown program(s): %s"
            % ", ".join(repr(p) for p in unknown_programs)
        )
    program_set = set(programs)
    tier_set = set(tiers)
    rows = [
        fields for fields in all_rows
        if (not program_set or fields[0] in program_set)
        and (not tier_set or fields[1] in tier_set)
    ]
    if not rows:
        parts = []
        if programs:
            parts.append(
                "program(s) %s"
                % ", ".join(repr(p) for p in dict.fromkeys(programs))
            )
        if tiers:
            parts.append(
                "tier(s) %s"
                % ", ".join(repr(t) for t in dict.fromkeys(tiers))
            )
        desc = " and ".join(parts) if parts else "manifest"
        raise ValueError("selection matches no programs: %s" % desc)
    return rows


def parse_slice(text):
    match = re.fullmatch(r"([0-9]+)/([0-9]+)", text)
    if match is None or not 1 <= int(match[1]) <= int(match[2]):
        raise argparse.ArgumentTypeError(f"bad slice {text!r}: expected K/N with 1 <= K <= N")
    return int(match[1]), int(match[2])


def read_csv_with_header(path, *, strict=False):
    """Read leading `#` metadata lines, CSV fieldnames, and DictReader rows."""
    header = []
    with open(path, encoding="utf-8", newline="") as f:
        lines = iter(f)
        first_csv = None
        for line in lines:
            if line.startswith("# "):
                header.append(line[2:].rstrip("\r\n"))
            elif line.startswith("#"):
                header.append(line[1:].rstrip("\r\n"))
            else:
                first_csv = line
                break
        if first_csv is None:
            return header, [], []
        reader = csv.DictReader(itertools.chain([first_csv], lines), strict=strict)
        return header, list(reader.fieldnames or []), list(reader)


PROVENANCE_META_KEYS = frozenset({
    "date", "invargent", "compiler_sha256", "profile", "ocaml", "z3", "box", "machine",
    "strategies", "ablation_flags", "ablation_mode", "limit", "limits",
    "clause_comparison",
})


def parse_header_meta(header, keys=PROVENANCE_META_KEYS):
    """Extract known `key: value` provenance entries; reject duplicates."""
    meta = {}
    for line in header:
        if ":" not in line:
            continue
        key, val = line.split(":", 1)
        key = key.strip()
        if key not in keys:
            continue
        if key in meta:
            raise ValueError("duplicate provenance header key %r" % key)
        meta[key] = val.strip()
    return meta


# CHC solvers: how to run one on a file with a time limit. Each prints
# its verdict. A solver with "int" gets the integer reading of the clauses
# (-horn_int): Eldarica 2.3 mis-converts rational terms and prints
# ill-sorted models for them. A solver with "model" prints its solution
# after "sat" as SMT-LIB define-funs, which InvarGenT checks. A solver with
# "existential" also runs on clauses with an existential head; the others
# get "not CHC" for them. A solver whose command sets no time limit of its
# own ("own_limit": False) is stopped at the limit itself.
SOLVERS = {
    "spacer": {
        "int": False, "model": True, "existential": False, "own_limit": True,
        "exe": "z3",
        "version": ["z3", "--version"],
        # z3 prints the model only on request.
        "cmd": lambda path, limit: ["z3", "-T:%d" % limit, "fp.engine=spacer", "-in"],
        "stdin": lambda path: read_text(path) + "\n(get-model)\n",
    },
    # The same solver on the integer reading separates the solver from the
    # encoding.
    "spacer_int": {
        "int": True, "model": True, "existential": False, "own_limit": True,
        "exe": "z3",
        "version": ["z3", "--version"],
        "cmd": lambda path, limit: ["z3", "-T:%d" % limit, "fp.engine=spacer", "-in"],
        "stdin": lambda path: read_text(path) + "\n(get-model)\n",
    },
    "eldarica": {
        "int": True, "model": True, "existential": False, "own_limit": True,
        "exe": "eld",
        "version": ["eld", "-h"],
        "cmd": lambda path, limit: ["eld", "-ssol", "-t:%d" % limit, path],
        "stdin": lambda path: None,
    },
    "golem": {
        "int": True, "model": True, "existential": False, "own_limit": False,
        "exe": "golem",
        "version": ["golem", "--version"],
        "cmd": lambda path, limit: ["golem", "-l", "QF_LIA", "--print-witness", path],
        "stdin": lambda path: None,
    },
}


def parse_solvers(raw):
    """Parse a comma-separated --solvers value against SOLVERS.

    An empty string requests no CHC solvers; any other value must name only
    entries in SOLVERS, with duplicates removed in order.
    """
    if raw == "":
        return []
    parts = raw.split(",")
    unknown = list(dict.fromkeys(s for s in parts if s not in SOLVERS))
    if unknown:
        raise ValueError(
            "unknown solver(s): %s (known: %s)"
            % (", ".join(repr(s) for s in unknown), ", ".join(SOLVERS))
        )
    return list(dict.fromkeys(parts))


def verdict(out, status):
    if status is None:
        return "timeout"
    for line in out.splitlines():
        # PCSat appends its iteration count: "sat,2".
        word = line.strip().lower().split(",")[0]
        if word in ("sat", "unsat", "unknown", "timeout"):
            return word
    return "error"


CHECKER_REJECTION = re.compile(r"^Checker: \[(refuted|undecided)\] [^\n]+$", re.M)
LEGACY_GROUPED_CHECKER = re.compile(r"^Checker: \d+ obligations? fails?:$")
CHECKER_TIMING = re.compile(
    r"^Checker: (?P<obligations>[0-9]+) obligations, (?P<queries>[0-9]+) solver queries"
    r"(?: \((?P<quantified>[0-9]+) quantified\))?, (?P<seconds>[0-9]+\.[0-9]{3})s$", re.M)


def checker_timing(out):
    summaries = list(CHECKER_TIMING.finditer(out))
    if len(summaries) != 1:
        raise ToolError(f"expected one checker timing summary, found {len(summaries)}")
    return summaries[0]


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


def legacy_checker_verdict(headline):
    """Read the explicit verdict forms shared with the pre-witness archive."""
    if headline == UNKNOWN_HEADLINES[0] or headline.startswith(UNKNOWN_HEADLINES[1]):
        return "undecided"
    if headline == REFUTED_HEADLINES[0] or headline.startswith(REFUTED_HEADLINES[1]):
        return "refuted"
    return None


def checker_failure(out):
    """Return the checker headline and verdict for a failing compiler run.

    No checker diagnostic yields (None, None). A legacy grouped rejection has
    an empty verdict. A headline with verdict None signals a tool error.
    """
    rejection = CHECKER_REJECTION.search(out)
    if rejection:
        return rejection.group(), rejection.group(1)
    headline = next(
        (line for line in reversed(out.splitlines())
         if line.startswith("Checker:") and not CHECKER_TIMING.fullmatch(line)),
        None,
    )
    if headline is None:
        return None, None
    if LEGACY_GROUPED_CHECKER.fullmatch(headline):
        return headline, ""
    return headline, legacy_checker_verdict(headline)


REJECTION_KINDS = frozenset({"value_restriction", "parse_error", "search_failure"})
_NON_VALUE_LETREC = re.compile(
    r"^The right-hand side of let rec \S+ is not a value: "
    r"(?:a function, a constructor applied to values, or another variable"
    r"|evaluating it needs \S+ before \S+ is defined)$"
)
_NON_VALUE_GENERALIZED = re.compile(
    r"^The definition of \S+ is not a value, "
    r"so its type cannot be generalized over .+$"
)


def classify_rejection(out):
    r"""Classify a non-checker compiler refusal from its full untruncated output.

    >>> classify_rejection('File "p.gadt", line 1, characters 0-1:\nSyntax error\n')
    'parse_error'
    >>> classify_rejection('Lexer error: unterminated comment\n')
    'parse_error'
    >>> classify_rejection(
    ...     'The right-hand side of let rec ' + 'x' * 150
    ...     + ' is not a value: a function, a constructor applied to values, or another variable\n'
    ... )
    'value_restriction'
    >>> classify_rejection('The right-hand side of let rec x is not a value: '
    ...                    'evaluating it needs x before x is defined\n')
    'value_restriction'
    >>> classify_rejection(
    ...     'The definition of ' + 'x' * 150
    ...     + ' is not a value, so its type cannot be generalized over a\n'
    ... )
    'value_restriction'
    >>> classify_rejection('No answer in type: assert false is reachable\n')
    'search_failure'
    """
    for line in out.splitlines():
        if (_NON_VALUE_LETREC.fullmatch(line) is not None
                or _NON_VALUE_GENERALIZED.fullmatch(line) is not None):
            return "value_restriction"
        if (line == "Syntax error"
                or line.startswith("Syntax error: ")
                or line.startswith("Lexer error: ")):
            return "parse_error"
    return "search_failure"


def undecided_or(status, out):
    r"""The outcome of a check by InvarGenT.

    >>> undecided_or(2, "Checker: [refuted] 2 obligations fail:\n    solver answered unknown")
    'fails'
    >>> undecided_or(2, "Checker: z3 stopped responding")
    'error'

    A negative status means a signal killed the check, so it reached no
    verdict, whatever it printed before it died.

    >>> undecided_or(-9, "")
    'error'
    """
    if status == 0:
        return "passes"
    if status is None:
        return "timeout"
    if status < 0:
        return "error"
    headline, checker_verdict = checker_failure(out)
    if headline is not None and checker_verdict is None:
        return "error"
    if checker_verdict == "undecided":
        return "undecided"
    return "fails"


CLI_OPTION_ERROR = re.compile(
    r"^.+: (?:unknown option '[^']+'|option '[^']+' needs an argument|"
    r"wrong argument '[^']+'; option '[^']+' expects .+)\.$"
)


def cli_option_error(out, err):
    """Arg reports option errors before the compiler writes to stdout."""
    return None if out.strip() else next(
        (line.strip() for line in err.splitlines()
         if CLI_OPTION_ERROR.fullmatch(line.strip())), None)


class ToolError(Exception):
    """A tool or Horn export content-check failure that invalidates the run."""


class CheckerToolError(ToolError):
    """The checker could not run to a verdict."""


def run_horn_check(cmd, label, args, work):
    status, out, secs = run(cmd, effective_answer_timeout(args), cwd=work)
    outcome = undecided_or(status, out)
    if outcome == "error":
        if status < 0:
            raise CheckerToolError(f"{label}: killed by signal {-status}")
        headline, _ = checker_failure(out)
        raise CheckerToolError(f"{label}: {headline[:160]}")
    return outcome, out, secs


def normalize(text):
    return re.sub(r"\s+", " ", text).strip()


# Lexemes relevant to `let` headers after comments and strings are stripped.
# Identifiers start with an ASCII letter or underscore, so `0let` splits into
# `0` and `let` while `x0let` remains one identifier.
LEX_TOKEN = re.compile(
    r"[A-Za-z_][A-Za-z0-9_']*|[0-9]+|[():=,!]|[^\sA-Za-z0-9_():=,!]+"
)
NON_HEADER_KEYWORDS = frozenset({"let", "external", "datatype", "datacons", "type", "in"})


def _is_header_token(tok):
    if tok in ("(", ")", ",", "!"):
        return True
    if tok in NON_HEADER_KEYWORDS:
        return False
    ch = tok[0]
    return ("a" <= ch <= "z") or ("A" <= ch <= "Z") or ch == "_"


def annotations(source):
    """Count type annotations on definitions outside comments and strings.

    >>> annotations('let f : Int -> Int = fun x -> x')
    1
    >>> annotations('let rec f (x, y) : (Int, Int) -> Int = x')
    1
    >>> annotations('let x = 0let f : Integer 1 = 1')
    1
    >>> annotations('external let f : Int -> Int = "id"\\n(* let g : Int = 0 *)')
    0
    >>> annotations('(**) Example: let f : Integer 0 = 0 *) let x = 0')
    0
    >>> annotations('(** doc *) let f : Int = 0\\nlet s = "let h : Int = 0"')
    1
    >>> annotations('let f x =\\n  let rec g : Integer n = x in g')
    1
    """
    tokens = LEX_TOKEN.findall(without_comments_and_strings(source))
    count = 0
    i = 0
    n = len(tokens)
    while i < n:
        tok = tokens[i]
        if tok == "external" and i + 1 < n and tokens[i + 1] == "let":
            i += 2
            continue
        if tok == "let":
            j = i + 1
            while j < n and _is_header_token(tokens[j]):
                j += 1
            if j > i + 1 and j < n and tokens[j] == ":":
                count += 1
                i = j + 1
                continue
        i += 1
    return count


def annotated_in_unannotated_tiers(rows=None, examples_dir=None):
    """Return (program, tier, count) for dsolve/gadt rows with annotations."""
    if rows is None:
        rows = load_programs()
    if examples_dir is None:
        examples_dir = EXAMPLES
    offenders = []
    for name, tier, _flags, _tags, _note in rows:
        if not name:
            raise ValueError("empty program name in programs.tsv")
        if tier not in KNOWN_TIERS:
            raise ValueError("unknown tier %r for program %r" % (tier, name))
        path = os.path.join(examples_dir, name + ".gadt")
        if not os.path.isfile(path):
            raise FileNotFoundError(path)
        if tier not in UNANNOTATED_TIERS:
            continue
        with open(path, encoding="utf-8") as f:
            count = annotations(f.read())
        if count:
            offenders.append((name, tier, count))
    return offenders


STRING = r'"(?:[^"\\]|\\(?:[\s\S]|\Z))*(?:"|\Z)'
CODE_GAP = re.compile(r"\(\*\*?|" + STRING)
COMMENT_TOKEN = re.compile(
    r"\(\*|\*\)|" + STRING + r"""|''|'(?:[^'\\]|\\(?:[0-9]{3}|x[0-9a-fA-F]{2}|.))'"""
)
# Multi-character lexemes from Lexer.mll must stay together.
SIGNATURE_TOKEN = re.compile(
    r"[A-Za-z][A-Za-z0-9_']*|-?[0-9]+|-->|->|==>|<=|\+=|&&|\.\.|"
    r"\\(?:bot|top|sqcup|sqcap|A|E|/)|/\\|\*\)|[^ \t\r\n]"
)
# Canonical rule for target-signature comparison: spellings that src/Lexer.mll's
# Lexer.token reads as the same token (`->` and `→`, `all` and `∀`, etc.), mapped
# to the printer's spelling. Spacing and plain comments drop out; doc comments
# and string payloads stay verbatim, as printed (unlike the lexer, which decodes
# escapes such as \n in strings).
LEXER_ALIASES = {
    "->": "→", "-->": "⟶", "==>": "⟹", "<=": "≤", "&&": "∧",
    "ex": "∃", "exists": "∃", "\\E": "∃", "all": "∀", "\\A": "∀",
    "\\bot": "⊥", "top": "⊤", "\\top": "⊤",
    "\\sqcup": "⊔", "\\/": "⊔", "\\sqcap": "⊓", "/\\": "⊓",
}
MARKER = re.compile(r"(?<![\w'])(?:efunction|ematch|eif)(?![\w'])")
ASSERTION = re.compile(r"(?<![\w'])assert\s+(?:num|type)(?![\w'])")
VALUE_SIGNATURE = re.compile(r"^val(?=[ \t\n])[^\n]*(?:\n[ \t]+[^\n]*)*", re.M)


def _code_gaps(source):
    """Yield the spans of strings and nested comments, with no end for an unclosed comment."""
    depth = offset = 0
    while True:
        tokens = COMMENT_TOKEN if depth else CODE_GAP
        match = tokens.search(source, offset)
        if match is None:
            break
        offset = match.end()
        token = match.group()
        if depth == 0:
            start = match.start()
        if token.startswith('"') and depth == 0:
            yield start, offset
        elif token.startswith("(*"):
            depth += 1
        elif token == "*)" and depth:
            depth -= 1
            if depth == 0:
                yield start, offset
    if depth:
        yield start, None


def _code_tokens(text, start, end):
    return [LEXER_ALIASES.get(token, token)
            for token in SIGNATURE_TOKEN.findall(text, start, end)]


def signature_tokens(text):
    """Tokenize as Lexer.token reads: layout, plain comments and alias spellings drop out; strings and doc comments stay verbatim."""
    tokens = []
    offset = 0
    for start, end in _code_gaps(text):
        tokens.extend(_code_tokens(text, offset, start))
        if end is None:
            tokens.append(text[start:])
            return tokens
        # The lexer rejects (*) at top level. Keep it visible like an unclosed comment.
        if text.startswith(('"', "(**", "(*)"), start):
            tokens.append(text[start:end])
        offset = end
    tokens.extend(_code_tokens(text, offset, len(text)))
    return tokens


def without_comments_and_strings(source):
    r"""Preserve layout and token boundaries while hiding text in literals and comments.

    >>> code = without_comments_and_strings('(* eif (* assert num *) *) efunction "(* ematch"')
    >>> MARKER.findall(code)
    ['efunction']
    >>> code = without_comments_and_strings('assert (* eif *) type x = x')
    >>> [hint.split() for hint in ASSERTION.findall(code)]
    [['assert', 'type']]
    >>> MARKER.findall(without_comments_and_strings('f\'"\' efunction" '))
    []
    >>> signature = 'external val primitive : ∃n. A n\nval f :\n   ∃n. A n\nval g : A'
    >>> ['∃' in val for val in VALUE_SIGNATURE.findall(without_comments_and_strings(signature))]
    [True, False]
    """
    parts = []
    offset = 0
    for start, end in _code_gaps(source):
        parts.append(source[offset:start])
        if end is None:
            return "".join(parts)
        parts.append(('"' if source[start] == '"' else " ")
                     + "\n" * source.count("\n", start, end))
        offset = end
    parts.append(source[offset:])
    return "".join(parts)


HEADER = {
    "rules": re.compile(r"^; Clauses: (\d+) rules, (\d+) queries\.?$", re.M),
    "existential": re.compile(r"^; Existential heads: (\d+)\.?$", re.M),
    "quantified": re.compile(r"^; Quantified bodies: (\d+)\.?$", re.M),
    "predicates": re.compile(r"^; (?:pre|inv|post)_", re.M),
}
HEADER_PREFIXES = (
    ("rules", "; Clauses:"),
    ("existential", "; Existential heads:"),
    ("quantified", "; Quantified bodies:"),
)


def horn_stats(path):
    """Validate a published Horn export's leading header and final
    `(check-sat)`, and return its counts. Raises ToolError on failure."""
    label = os.path.basename(path)
    try:
        with open(path, encoding="utf-8") as f:
            text = f.read()
    except UnicodeDecodeError as e:
        raise ToolError(f"{label}: Horn export is not valid UTF-8 ({e})") from e
    if not text.rstrip().endswith("\n(check-sat)"):
        raise ToolError(f"{label}: Horn export missing final (check-sat)")
    header_lines = list(itertools.takewhile(lambda line: line.startswith(";"),
                                            text.splitlines()))
    header = "\n".join(header_lines)
    matches = {}
    bad = []
    for key, prefix in HEADER_PREFIXES:
        lines = [line for line in header_lines if line.startswith(prefix)]
        m = HEADER[key].fullmatch(lines[0]) if len(lines) == 1 else None
        if m is None:
            bad.append(key)
        else:
            matches[key] = m
    if bad:
        raise ToolError(
            f"{label}: Horn export header check failed ({', '.join(bad)})"
        )
    return {
        "predicates": len(HEADER["predicates"].findall(header)),
        "rules": int(matches["rules"].group(1)),
        "queries": int(matches["rules"].group(2)),
        "existential": int(matches["existential"].group(1)),
        "quantified": int(matches["quantified"].group(1)),
    }


def solve(res, prefix, entry, st, horn, horn_int, solvers, flags, gadt, work, args):
    """Run each solver on the clauses of one export and check its solution.
    The columns get the prefix, and InvarGenT gets the flags of the entry
    mode the clauses were exported with."""
    for solver in solvers:
        col = prefix + solver
        if st["predicates"] == 0:
            # The source gives every numeric constraint, or there is none.
            res[col] = ("nothing to infer" if st["queries"] or st["quantified"]
                        else "no numeric constraint")
            continue
        spec = SOLVERS[solver]
        if (st["existential"] or st["quantified"]) and not spec["existential"]:
            res[col] = "not CHC"
            continue
        path = horn_int if spec["int"] else horn
        if path is None or not os.path.exists(path):
            res[col] = "error"
            continue
        status, stdout, stderr, secs = run_split(
            spec["cmd"](path, args.chc_timeout),
            args.chc_timeout + (10 if spec["own_limit"] else 0),
            cwd=work,
            stdin=spec["stdin"](path),
        )
        v = verdict(stdout + stderr, status)
        res[col] = v
        res[col + "_time"] = "%.2f" % secs
        if v == "sat" and spec["model"]:
            model = os.path.join(work, col + ".model")
            with open(model, "w", encoding="utf-8") as f:
                f.write(stdout)
            if stderr:
                with open(os.path.join(work, col + ".stderr"), "w", encoding="utf-8") as f:
                    f.write(stderr)
            outcome, _, _ = run_horn_check(
                checked_invargent_cmd(
                    EXE,
                    ["-no_sig", "-horn_model", col + ".model"]
                    + entry + (["-horn_int"] if spec["int"] else []),
                    flags, gadt, args,
                ),
                col + "_model", args, work)
            res[col + "_model"] = outcome


ENTRIES = re.compile(r"^; Entries \(-horn_entry \w+\): (.*)$", re.M)
# A toplevel signature of the .gadti, and the constraint of its scheme.
VAL = re.compile(r"^val ([\w']+) :\s*(?:∀[^\[.]*(?:\[([^\]]*)\])?\.)?", re.M)


def root_preconditions(horn, gadti):
    """The roots the export gives an entry, and for each one with a
    constrained scheme, the constraint as the signature prints it."""
    m = ENTRIES.search(read_text(horn))
    roots = [] if not m or m.group(1) == "none" else m.group(1).split(", ")
    vals = VAL.findall(read_text(gadti)) if os.path.exists(gadti) else []
    pres = []
    for root in dict.fromkeys(roots):
        same = [phi for name, phi in vals if name == root]
        # The export names roots without a definition location.
        if len(same) == 1 and same[0]:
            pres.append("%s: %s" % (root, normalize(same[0])))
    return roots, pres


def _smt_tokenize(text):
    """Tokenize SMT-LIB 2 text into parentheses, quoted symbols, string
    literals, and simple tokens, skipping whitespace and `;` comments."""
    tokens = []
    i = 0
    n = len(text)
    while i < n:
        c = text[i]
        if c in " \t\r\n":
            i += 1
        elif c == ";":
            j = text.find("\n", i)
            i = n if j < 0 else j + 1
        elif c in "()":
            tokens.append(c)
            i += 1
        elif c == "|":
            j = text.find("|", i + 1)
            if j < 0:
                raise ValueError("unclosed SMT-LIB quoted symbol")
            tokens.append(text[i:j + 1])
            i = j + 1
        elif c == '"':
            j = i + 1
            while j < n:
                if text[j] == '"':
                    if j + 1 < n and text[j + 1] == '"':
                        j += 2
                    else:
                        j += 1
                        break
                else:
                    j += 1
            else:
                raise ValueError("unclosed SMT-LIB string literal")
            tokens.append(text[i:j])
            i = j
        else:
            j = i + 1
            while j < n and text[j] not in ' \t\r\n();|"':
                j += 1
            tokens.append(text[i:j])
            i = j
    return tokens


def _smt_parse_sexps(text):
    """Parse SMT-LIB 2 text into a list of S-expressions, failing closed on
    unbalanced parentheses."""
    stack = [[]]
    for tok in _smt_tokenize(text):
        if tok == "(":
            lst = []
            stack[-1].append(lst)
            stack.append(lst)
        elif tok == ")":
            if len(stack) == 1:
                raise ValueError("unexpected ')' in SMT-LIB")
            stack.pop()
        else:
            stack[-1].append(tok)
    if len(stack) != 1:
        raise ValueError("unclosed '(' in SMT-LIB")
    return stack[0]


_SMT_SIMPLE_SYMBOL = re.compile(
    r"\A[A-Za-z~!@$%^&*_\-+=<>.?/][A-Za-z0-9~!@$%^&*_\-+=<>.?/]*\Z"
)
_SMT_RESERVED = frozenset({
    "_", "!", "as", "let", "exists", "forall", "match", "par",
    "BINARY", "DECIMAL", "HEXADECIMAL", "NUMERAL", "STRING",
})


def _smt_is_simple_symbol(tok):
    return bool(_SMT_SIMPLE_SYMBOL.match(tok)) and tok not in _SMT_RESERVED


def _smt_is_symbol(tok):
    """Whether `tok` is an SMT-LIB 2 symbol (non-empty quoted `|...|` or
    non-reserved simple symbol), rejecting numerals, decimals, bitvectors,
    keywords, and string literals."""
    if not isinstance(tok, str) or not tok:
        return False
    if tok.startswith("|") and tok.endswith("|"):
        return len(tok) >= 3
    return _smt_is_simple_symbol(tok)


def _smt_symbol_key(tok):
    """Canonical lookup key for an SMT-LIB 2 token: unquote `|s|` when `s` is
    a non-reserved simple symbol, leaving non-simple quoted symbols and
    non-symbol tokens untouched."""
    if len(tok) >= 3 and tok[0] == "|" and tok[-1] == "|":
        inner = tok[1:-1]
        if _smt_is_simple_symbol(inner):
            return inner
    return tok


def _smt_binding_pairs(expr):
    """Validate `(forall|exists|let ((v rhs) ...) body)` and return
    `(head, [(key, rhs), ...], body)` with normalized binder keys, failing
    closed on malformed, non-symbol, or duplicate binders."""
    head = expr[0]
    if len(expr) != 3 or not isinstance(expr[1], list) or not expr[1]:
        raise ValueError("malformed SMT-LIB %s form" % head)
    pairs = []
    seen = set()
    for binding in expr[1]:
        if (not isinstance(binding, list) or len(binding) != 2
                or not _smt_is_symbol(binding[0])):
            raise ValueError("malformed SMT-LIB %s binder" % head)
        name = binding[0]
        key = _smt_symbol_key(name)
        if key in seen:
            raise ValueError("duplicate SMT-LIB %s binder: %s" % (head, name))
        seen.add(key)
        pairs.append((key, binding[1]))
    return head, pairs, expr[2]


class _SmtBinder:
    """One binder of a `forall`, `exists` or `let`. `first` is the position
    of the first symbol that resolves to it; `fresh` is its canonical name."""

    __slots__ = ("first", "fresh")

    def __init__(self):
        self.first = None
        self.fresh = None


def _smt_resolve_binders(expr):
    """The one scoping pass over `forall`, `exists` and `let`.

    Returns `(tree, free)`. In `tree`, each symbol bound by one of these
    forms becomes its `_SmtBinder`, a quantifier or `let` becomes a tuple
    `(head, [(binder, sort or resolved rhs), ...], resolved body)`, and other
    lists stay lists. `free` holds the canonical key of every unbound token
    and every token of a quantifier or `as` sort. Simple symbols and their
    `|...|`-quoted spellings share one key during binder resolution;
    non-simple quoted symbols and printed free symbols keep their original
    spelling. A `let` resolves its right-hand sides in the outer scope.
    Symbols are visited in pre-order, so a binder's `first` orders it by its
    first occurrence in its body.
    """
    free = set()
    clock = [0]

    def scoped(env, names, binders, body):
        # One environment for the whole walk: install the binders, resolve
        # the body, then restore what they shadowed. Binder keys are
        # distinct, and no binding maps to None.
        shadowed = [(name, env.get(name)) for name in names]
        env.update(zip(names, binders))
        resolved = walk(body, env)
        for name, old in shadowed:
            if old is None:
                del env[name]
            else:
                env[name] = old
        return resolved

    def walk(node, env):
        if isinstance(node, str):
            key = _smt_symbol_key(node)
            binder = env.get(key)
            if binder is None:
                free.add(key)
                return node
            if binder.first is None:
                binder.first = clock[0]
            clock[0] += 1
            return binder
        if not node:
            return []
        head = node[0]
        if head in ("forall", "exists"):
            _, pairs, body = _smt_binding_pairs(node)
            for _, sort_expr in pairs:
                walk(sort_expr, {})
            binders = [(_SmtBinder(), sort_expr) for _, sort_expr in pairs]
            return (head, binders, scoped(env, [key for key, _ in pairs],
                                          [b for b, _ in binders], body))
        if head == "let":
            _, pairs, body = _smt_binding_pairs(node)
            # Every right-hand side sees the outer scope, before any of
            # this let's binders is installed.
            bindings = [(_SmtBinder(), walk(rhs, env)) for _, rhs in pairs]
            return (head, bindings, scoped(env, [key for key, _ in pairs],
                                           [b for b, _ in bindings], body))
        if head == "as" and len(node) == 3:
            # The second operand of `(as ident sort)` is a sort expression,
            # never a bound term variable.
            return [head, walk(node[1], env), walk(node[2], {})]
        return [walk(sub, env) for sub in node]

    return walk(expr, {}), free


def _smt_format_sexp(expr):
    if isinstance(expr, str):
        return expr
    return "(" + " ".join(_smt_format_sexp(sub) for sub in expr) + ")"


def _smt_alpha_normalize(expr):
    """Alpha-normalize `forall`, `exists`, and `let` binders in one SMT-LIB
    S-expression. Quantifier binders are ordered by first free occurrence in
    the body (then unused binders by sort) so counter shifts across digit
    boundaries do not alter the canonical form."""
    tree, free = _smt_resolve_binders(expr)
    counter = [0]

    def fresh():
        while True:
            idx = counter[0]
            counter[0] += 1
            key = "_v%d" % idx
            if key not in free:
                return "|%s|" % key

    def go(node):
        if isinstance(node, str):
            return node
        if isinstance(node, _SmtBinder):
            return node.fresh
        if isinstance(node, list):
            return [go(sub) for sub in node]
        head, binders, body = node
        if head == "let":
            new_bindings = []
            for binder, rhs in binders:
                norm_rhs = go(rhs)
                binder.fresh = fresh()
                new_bindings.append([binder.fresh, norm_rhs])
            return [head, new_bindings, go(body)]
        used = sorted((b for b in binders if b[0].first is not None),
                      key=lambda b: b[0].first)
        unused = sorted((b for b in binders if b[0].first is None),
                        key=lambda b: _smt_format_sexp(b[1]))
        new_binders = []
        for binder, sort_expr in used + unused:
            binder.fresh = fresh()
            new_binders.append([binder.fresh, sort_expr])
        return [head, new_binders, go(body)]

    return _smt_format_sexp(go(tree))


def clauses_of(path):
    """Return alpha-normalized SMT-LIB S-expressions from a Horn export.

    Reads SMT-LIB 2 commands from `path`, ignoring `;` comments and
    whitespace, and alpha-normalizes `forall`, `exists`, and `let` binders.
    Binder names must be symbols; a simple symbol and its `|...|`-quoted
    spelling resolve to the same binder, while non-simple quoted symbols and
    printed free symbols keep their spelling. Quantifier binders are ordered
    by their first free occurrence in the body, and unused ones by sort.
    Does not rewrite `define-fun` parameters, sort expressions, term
    attributes (`!`), `match` binders, or commutative/associative operand
    order. Raises `ValueError` on malformed S-expressions or binder lists
    and `RecursionError` on nesting beyond Python's recursion limit.
    """
    return [_smt_alpha_normalize(s) for s in _smt_parse_sexps(read_text(path))]


def checker_items(out):
    """Where the checker stopped: the items its message names, one for
    each obligation that fails."""
    lines = out.splitlines()
    for i, line in enumerate(lines):
        if line.startswith("Checker:"):
            block = [line]
            for l in lines[i + 1:]:
                if not l.startswith("  "):
                    break
                block.append(l)
            if len(block) > 1:
                block = block[1:]
            return [l.rsplit(", in ", 1)[-1][:160] if ", in " in l else l.strip()[:160]
                    for l in block]
    return []


def check_horn_export(path):
    """Return True if a valid Horn export exists at path, False if absent.
    Raises ToolError if a file exists at path and fails the content check."""
    if not os.path.exists(path):
        return False
    horn_stats(path)
    return True


def export_and_check_answer(cmd, path, res, args, work):
    """Export the clauses and check InvarGenT's answer against them in one
    invocation. Retry a completed run that leaves no export. A published
    export that fails the content check raises ToolError. Return the last
    attempt's time."""
    label = os.path.basename(path)
    outcome, out, secs = run_horn_check(cmd, label, args, work)
    exported = check_horn_export(path)
    if not exported:
        if outcome != "timeout":
            outcome, out, secs = run_horn_check(cmd, label, args, work)
            exported = check_horn_export(path)
        note = "%s: %s" % (label, "exported on a second try" if exported else "no export")
        previous = res.get("any_export_note")
        res["any_export_note"] = previous + "; " + note if previous else note
    return outcome, out, exported, secs


def entry_any(res, name, st, horn, solvers, flags, work, args):
    """The same problem with every root started from every input
    (-horn_entry any): InvarGenT's answer checked against it, and the
    solvers run on it."""
    gadt = name + ".gadt"
    entry = ["-horn_entry", "any"]
    horn_any = os.path.join(work, name + ".any.smt2")
    horn_any_int = os.path.join(work, name + ".any.int.smt2")
    # InvarGenT's answer solves these clauses only when the precondition it
    # inferred for every root holds of every input.
    outcome, out, complete, secs = export_and_check_answer(
        checked_invargent_cmd(
            EXE,
            ["-no_sig"] + entry + ["-horn", name + ".any.smt2", "-horn_check_answer"],
            flags, gadt, args,
        ),
        horn_any, res, args, work)
    res["any_answer_solves_time"] = "%.2f" % secs
    if not complete:
        res["any_export"] = "error"
        for s in solvers:
            res["any_" + s] = "error"
        return
    res["any_answer_solves"] = outcome
    res["any_answer_stops_at"] = checker_items(out)
    st_any = horn_stats(horn_any)
    res["any_export"] = ("not CHC" if st_any["existential"] or st_any["quantified"]
                         else "ok")
    roots, pres = root_preconditions(horn_any, os.path.join(work, name + ".gadti"))
    res["roots"] = ", ".join(roots)
    res["root_preconditions"] = "; ".join(pres)
    try:
        res["entries_differ"] = (
            "yes" if clauses_of(horn) != clauses_of(horn_any) else "no"
        )
    except (ValueError, RecursionError) as e:
        res["entries_differ"] = ""
        note = "clause comparison failed: %s" % e
        previous = res.get("any_export_note")
        res["any_export_note"] = previous + "; " + note if previous else note
    res["any_expected"] = expected(res, "")
    if any(SOLVERS[s]["int"] for s in solvers):
        outcome, out, complete, secs = export_and_check_answer(
            checked_invargent_cmd(
                EXE,
                ["-no_sig"] + entry
                + ["-horn_int", "-horn", name + ".any.int.smt2", "-horn_check_answer"],
                flags, gadt, args,
            ),
            horn_any_int, res, args, work)
        res["any_answer_solves_int_time"] = "%.2f" % secs
        if complete:
            res["any_answer_solves_int"] = outcome
            res["any_answer_stops_at_int"] = checker_items(out)
            res["any_expected_int"] = expected(res, "_int")
        else:
            horn_any_int = None
    solve(res, "any_", entry, st_any, horn_any, horn_any_int, solvers, flags, gadt,
          work, args)


def only_entry_failures(stops):
    return bool(stops) and all(item.startswith("the entry of ") for item in stops)


def expected(res, suffix):
    """Predict the verdict for one arithmetic reading of the `any` export."""
    answer = res.get("any_answer_solves" + suffix)
    if answer == "passes":
        return "sat"
    if (answer == "fails" and res.get("answer_solves" + suffix) == "passes"
            and only_entry_failures(res.get("any_answer_stops_at" + suffix, []))):
        return "unsat"
    return ""


def reading_suffix(solver):
    return "_int" if SOLVERS[solver]["int"] else ""


def expected_for(res, solver):
    return res.get("any_expected" + reading_suffix(solver), "")


def release_workdir(work, label, args):
    """Remove a run's work directory, or print its path under --keep.

    No CSV has a column for the path. An ablation cell can also take two runs,
    each with its own directory, so `label` names the run.
    """
    if args.keep:
        # One write, since the worker threads share stderr.
        sys.stderr.write(f"Kept {label}: {work}\n")
    else:
        shutil.rmtree(work, ignore_errors=True)


def evaluate(row, args, solvers):
    name, tier, flags, _tags, note = row
    flags = flags.split()
    work = tempfile.mkdtemp(prefix="invargent-bench-")
    res = {"program": name, "tier": tier, "flags": " ".join(flags), "note": note}
    try:
        raw, fhash = read_fixture(name)
        res["fixture_sha256"] = fhash
        gadt = name + ".gadt"
        with open(os.path.join(work, gadt), "wb") as f:
            f.write(raw)
        if not args.export_only:
            source = raw.decode("utf-8")
            code = without_comments_and_strings(source)
            res["annotations"] = annotations(source)
            res["source_lines"] = sum(bool(line.strip()) for line in source.splitlines())
            res["existential_markers"] = len(MARKER.findall(code))
            res["assertion_hints"] = len(ASSERTION.findall(code))
        compiler = args.compiler or EXE
        mode = ["-horn", name + ".smt2"]
        measure_checker = not args.export_only and args.entry == "inferred" and "-no_check" not in flags
        if measure_checker:
            mode.append("-time")
        cmd = checked_invargent_cmd(compiler, mode, flags, gadt, args)
        option_error = None
        if args.compiler is None:
            status, out, secs = run(cmd, args.infer_timeout, cwd=work)
        else:
            status, stdout, stderr, secs = run_split(cmd, args.infer_timeout, cwd=work)
            if status is not None and status > 0:
                option_error = cli_option_error(stdout, stderr)
            out = join_output(stdout, stderr)
        res["infer_time"] = "%.2f" % secs
        if status == 0 and "-auto" in flags:
            res["auto_settings"], res["auto_attempt"] = auto_winner(out)
            if measure_checker:
                seconds = [float(s) for s in AUTO_ATTEMPT.findall(out)]
                if len(seconds) != int(res["auto_attempt"]):
                    raise ToolError("expected one line for each of the %s -auto attempts, found %d"
                                    % (res["auto_attempt"], len(seconds)))
                res["auto_failed_time"] = "%.3f" % sum(seconds[:-1])
            flags = settle_flags(flags, res["auto_settings"])
        if status is None:
            res["invargent"] = "timeout"
        elif status < 0:
            # Killed by a signal, such as the system's memory limit: no verdict.
            res["invargent"] = "killed"
            res["detail"] = "signal %d" % -status
        elif option_error is not None:
            res["invargent"] = "error"
            res["tool_error"] = option_error
        elif status != 0:
            headline, checker_verdict = checker_failure(out)
            if headline is not None:
                res["detail"] = headline[:160]
                if checker_verdict is None:
                    res["invargent"] = "error"
                    res["tool_error"] = res["detail"]
                else:
                    res["invargent"] = "checker rejects"
                    res["checker_verdict"] = checker_verdict
            else:
                res["invargent"] = "rejects"
                res["detail"] = rejection_detail(out)
                res["rejection_kind"] = classify_rejection(out)
                res["budget_hints"] = format_budget_hints(
                    extract_budget_hints(out, strict=args.compiler is None)
                )
        else:
            res["invargent"] = "accepts"
            if "-no_check" not in flags:
                res["checker_verdict"] = "accepted"
            if measure_checker:
                summary = checker_timing(out)
                res["obligations"], res["checker_time"] = summary.group("obligations", "seconds")
        horn = os.path.join(work, name + ".smt2")
        st = horn_stats(horn) if os.path.exists(horn) else None
        if args.export_only:
            if status == 0:
                if st is not None:
                    res["horn_export"] = "yes"
                    res.update(st)
                else:
                    res["horn_export"] = "missing"
            return res
        signature_file = name + ".gadti"
        got = os.path.join(work, signature_file)
        # The compiler reports the export after closing the signature file.
        signature_complete = (status == 0 or
                              f"InvarGenT: Generated file {signature_file}" in out.splitlines())
        signature = (read_text(got, newline="") if signature_complete and os.path.exists(got)
                     else None)
        normalized_signature = normalize(signature) if signature is not None else None
        res["signature_sha256"] = signature_sha256(normalized_signature)
        if status == 0:
            reference = ANNOTATED_REFERENCES.get(name)
            target = os.path.join(EXAMPLES, (reference or name) + ".gadti.target")
            if signature is not None:
                vals = VALUE_SIGNATURE.findall(without_comments_and_strings(signature))
                res["definitions"] = len(vals)
                res["existential_signature"] = int(any("∃" in val for val in vals))
            # The examples #38 turned into rejections have no target, so
            # an acceptance of one is recorded rather than compared.
            if reference is None and not os.path.exists(target):
                res["expected_type"] = "no target"
            else:
                with open(target, "rb") as f:
                    reference_bytes = f.read()
                expected = reference_bytes.decode("utf-8")
                res["reference_target"] = os.path.basename(target)
                res["reference_sha256"] = hashlib.sha256(reference_bytes).hexdigest()
                res["expected_type"] = ("yes" if signature is not None and
                                        signature_tokens(signature) ==
                                        signature_tokens(expected) else "no")
        if res["invargent"] != "accepts" or st is None:
            return res
        res.update({k: st[k] for k in st})
        horn_int = os.path.join(work, name + ".int.smt2")
        if st["predicates"] and any(SOLVERS[s]["int"] for s in solvers):
            # The integer reading, and InvarGenT's answer checked against it.
            outcome, _, secs = run_horn_check(
                checked_invargent_cmd(
                    EXE,
                    ["-no_sig", "-horn_int", "-horn", name + ".int.smt2", "-horn_check_answer"],
                    flags, gadt, args,
                ),
                "answer_solves_int", args, work)
            res["answer_solves_int_time"] = "%.2f" % secs
            exported_int = check_horn_export(horn_int)
            if args.entry == "any" and not exported_int:
                horn_int = None
            else:
                res["answer_solves_int"] = outcome
        if st["predicates"]:
            # InvarGenT's own answer must solve the clauses: the export asks
            # no more than the problem InvarGenT solved.
            outcome, _, secs = run_horn_check(
                checked_invargent_cmd(EXE, ["-no_sig", "-horn_check_answer"], flags, gadt, args),
                "answer_solves", args, work)
            res["answer_solves"] = outcome
            res["answer_solves_time"] = "%.2f" % secs
        solve(res, "", [], st, horn, horn_int, solvers, flags, gadt, work, args)
        if args.entry == "any" and st["predicates"] \
                and not (st["existential"] or st["quantified"]):
            entry_any(res, name, st, horn, solvers, flags, work, args)
        return res
    except ToolError as e:
        res["invargent"] = "error"
        res["tool_error"] = str(e)
        return res
    finally:
        release_workdir(work, name, args)


# The search under a contract can take far longer than the inference that
# produced it. When this limit was chosen, no run ended between 240 s and 570 s,
# so the load of the machine did not decide an outcome.
VERIFY_TIMEOUT_S = 360
# How `-verify` can fail on the interface the same compiler has just written.
ROUND_TRIP_LINES = (
    ("no_convergence", re.compile(r"^No answer in [a-z]+: Answers do not converge$")),
    ("no_answer", re.compile(r"^No answer in [a-z]+: .+$")),
    ("contradiction", re.compile(r"^Contradiction in [a-z]+: .+$")),
    ("less_general", re.compile(r"^The interface \S+ requires a more general type for .+$")),
    ("contract_undecided", re.compile(r"^The interface \S+ could not be verified for .+$")),
)
AUTO_SETTINGS = re.compile(r"^InvarGenT: Auto settings: (.+) \(attempt ([1-9][0-9]*)\)$", re.M)
AUTO_ATTEMPT = re.compile(
    r"^InvarGenT: Auto attempt [0-9]+ \(.+\): (?:ok|failed|timeout) \(([0-9]+\.[0-9]{3})s\)$", re.M)
ROUND_TRIP_FAILURES = (*(kind for kind, _ in ROUND_TRIP_LINES),
                       "refuted", "undecided", "timeout", "killed", "other")


def round_trip_outcome(status, out):
    r"""The `round_trip` and `detail` cells of one `-verify` run.

    >>> round_trip_outcome(0, "")
    ('verified', '')
    >>> round_trip_outcome(2, 'File "p.gadt", line 5:\n'
    ...     'No answer in type: Answers do not converge\n'
    ...     'Note: Callee guard originates here.\n')
    ('no_convergence', 'No answer in type: Answers do not converge')
    >>> round_trip_outcome(2, "Checker: [refuted] 2 obligations fail:")
    ('refuted', 'Checker: [refuted] 2 obligations fail:')
    >>> round_trip_outcome(2, "Interface p.gadti declares val f, which is not defined in p.gadt")
    ('other', 'Interface p.gadti declares val f, which is not defined in p.gadt')
    """
    if status is None:
        return "timeout", ""
    if status < 0:
        return "killed", "signal %d" % -status
    if status == 0:
        return "verified", ""
    headline, checker_verdict = checker_failure(out)
    if headline is not None:
        if not checker_verdict:
            raise ToolError(headline[:160])
        return checker_verdict, headline[:160]
    for line in out.splitlines():
        for kind, form in ROUND_TRIP_LINES:
            if form.fullmatch(line):
                return kind, line[:160]
    return "other", rejection_detail(out)


def auto_winner(out):
    """The settings and the attempt number of a successful -auto run."""
    winners = AUTO_SETTINGS.findall(out)
    if len(winners) != 1:
        raise ToolError(f"expected one line of -auto settings, found {len(winners)}")
    return winners[0]


def verify_flags(flags, out):
    r"""The flags of the `-verify` run that follows a successful run of `flags`.

    The compiler refuses `-auto` beside `-verify`, so the settings under which
    the first run succeeded replace it.

    >>> verify_flags(["-full_annot"], "")
    ['-full_annot']
    >>> verify_flags(["-auto"], "InvarGenT: Auto settings: -prefer_guess (attempt 5)\n")
    ['-prefer_guess']
    >>> verify_flags(["-auto"], "InvarGenT: Auto settings: initial (attempt 1)\n")
    []
    """
    if "-auto" not in flags:
        return flags
    return settle_flags(flags, auto_winner(out)[0])


def round_trip(row, args):
    """Infer one program's interface, then verify the program against it."""
    name, tier, flags, _tags, _note = row
    flags = flags.split()
    work = tempfile.mkdtemp(prefix="invargent-round-trip-")
    gadt = name + ".gadt"
    interface = os.path.join(work, name + ".gadti")
    res = {"program": name, "tier": tier, "flags": " ".join(flags)}
    try:
        raw, res["fixture_sha256"] = read_fixture(name)
        with open(os.path.join(work, gadt), "wb") as f:
            f.write(raw)

        status, out, secs = run(checked_invargent_cmd(EXE, [], flags, gadt, args),
                                args.infer_timeout, cwd=work)
        res["infer_time"] = "%.2f" % secs
        outcome, detail = round_trip_outcome(status, out)
        if outcome != "verified":
            res["invargent"] = (outcome if outcome in ("timeout", "killed") else
                                "checker rejects" if outcome in ("refuted", "undecided")
                                else "rejects")
            res["detail"] = detail
            return res
        res["invargent"] = "accepts"
        digest = file_sha256(interface)
        status, out, secs = run(
            checked_invargent_cmd(EXE, ["-verify"], verify_flags(flags, out), gadt, args),
            args.verify_timeout, cwd=work)
        res["time"] = "%.2f" % secs
        res["round_trip"], res["detail"] = round_trip_outcome(status, out)
        if file_sha256(interface) != digest:
            raise ToolError("-verify changed the interface it reads")
    except (OSError, ToolError) as e:
        res["tool_error"] = str(e)
    finally:
        release_workdir(work, name, args)
    return res


def write_round_trip(results, tc, args, manifest_size):
    columns = ["program", "tier", "invargent", "infer_time", "round_trip", "time",
               "detail", "flags", "fixture_sha256"]
    path = os.path.join(args.out, "round_trip.csv")
    with open(path, "w", encoding="utf-8", newline="") as f:
        for line in tc + [limits_line(args, include_chc=False), "programs: %d" % manifest_size]:
            f.write(f"# {line}\n")
        w = csv.DictWriter(f, fieldnames=columns, extrasaction="ignore")
        w.writeheader()
        w.writerows(results)
    accepted = [r for r in results if r["invargent"] == "accepts"]
    print("%d of %d accepted programs verify" % (
        sum(r["round_trip"] == "verified" for r in accepted), len(accepted)), file=sys.stderr)
    print(f"Wrote {path}", file=sys.stderr)


# The ablation: InvarGenT alone, with each proposal strategy switched off in
# turn (-disable). The checker is off (-no_check): the question is what the
# search infers, and the checker's verdicts depend on the machine's load.
ABLATION_FLAGS = ["-no_check", "-no_verif", "-no_ml", "-reached"]
NO_CYCLES_VARIANT = "no_cycles"
REACHED = re.compile(r"^Strategies reached: (.*)$", re.M)
HINT_LINE_PREFIXES = ("Perhaps", "To allow", "To skip")
# Closed allowlist of the budget-limit hints `src/InvarGenT.ml` prints on exit.
BUDGET_HINT_FLAGS = (
    "-term_abduction_timeout",
    "-term_abduction_fail",
    "-num_abduction_timeout",
    "-num_abduction_candidates",
    "-num_search_rows",
    "-guard_abduction_work",
    "-num_abduction_fail",
    "-iterations_timeout",
)
BUDGET_HINT_LINE = re.compile(
    r"^Perhaps increase the (-[a-z][a-z0-9_]*) parameter"
    r"(?:\.| or try one of the options: .*\.)$"
)


def extract_budget_hints(out, *, strict=True):
    r"""Extract emitted `Perhaps increase` budget parameters from compiler output.

    Reads only lines whose stripped text starts with `Perhaps increase` and,
    when `strict` is true (the default, used for the checkout's own compiler),
    fails closed on any unrecognized wording or parameter outside
    `BUDGET_HINT_FLAGS`. With `strict=False` (used for external `--compiler`
    binaries), unrecognized `Perhaps increase` lines
    are skipped while recognized parameters are kept. Non-budget hints (`To
    allow`, `To skip`, `Perhaps some`), diagnostic lines (including mid-line
    text), and `Strategies reached:` lines are ignored.

    >>> extract_budget_hints(
    ...     "No answer in num: numerical abduction failed\n"
    ...     "Perhaps increase the -num_abduction_timeout parameter.\n"
    ...     "Perhaps increase the -num_abduction_candidates parameter.\n"
    ...     "Perhaps increase the -num_abduction_fail parameter.\n"
    ...     "Strategies reached: fixed_for_retry\n"
    ... )
    ['-num_abduction_timeout', '-num_abduction_candidates', '-num_abduction_fail']
    >>> extract_budget_hints(
    ...     "Perhaps increase the -iterations_timeout parameter or try one "
    ...     "of the options: -more_existential, -prefer_guess, -prefer_bound_to_local.\n"
    ...     "Perhaps some definition is used with requirements on its inferred postcondition.\n"
    ... )
    ['-iterations_timeout']
    """
    hints = []
    seen = set()
    for raw_line in out.splitlines():
        line = raw_line.strip()
        if not line.startswith("Perhaps increase"):
            continue
        m = BUDGET_HINT_LINE.match(line)
        if not m:
            if not strict:
                continue
            raise ValueError("unrecognized budget hint line: %r" % line)
        flag = m.group(1)
        if flag not in BUDGET_HINT_FLAGS:
            if not strict:
                continue
            raise ValueError(
                "unknown budget hint parameter %r in line: %r" % (flag, line)
            )
        if flag not in seen:
            seen.add(flag)
            hints.append(flag)
    return hints


def format_budget_hints(hints):
    return ",".join(hints)


def rejection_detail(out):
    r"""Last non-empty diagnostic line before trailing hints, capped at 160 chars.

    Stops at the first line whose stripped text begins with an entry in
    `HINT_LINE_PREFIXES` and ignores `Strategies reached:` lines.

    >>> rejection_detail(
    ...     'File "p.gadt", line 11, characters 18-43:\n'
    ...     "No answer in type: term abduction failed\n\n"
    ...     "Perhaps increase the -term_abduction_timeout parameter.\n"
    ... )
    'No answer in type: term abduction failed'
    """
    lines = []
    for line in out.splitlines():
        if line.lstrip().startswith(HINT_LINE_PREFIXES):
            break
        if line.strip() and not REACHED.match(line):
            lines.append(line.strip())
    return (lines[-1:] or [""])[0][:160]


def ablation_variant_flags(disable):
    """CLI flags for one ablation variant (`[]`, `['no_cycles']`, or `['<name>']`)."""
    if not disable:
        return []
    if disable == [NO_CYCLES_VARIANT]:
        return ["-no_cycles"]
    if NO_CYCLES_VARIANT in disable:
        raise ValueError("cannot combine %r with -disable" % NO_CYCLES_VARIANT)
    return ["-disable", ",".join(disable)]


def needs_no_cycles(row, reached, *, full=False):
    """Whether `--ablation` runs `-no_cycles` on this manifest row."""
    if full or reached is None:
        return True
    if "cyclic" in parse_tags(row[3], program=row[0]):
        return True
    return any(s.startswith("cycle_") or s == "alias_reuse" for s in reached)


def strategies(compiler=None):
    """The names -disable takes, as the binary lists them."""
    try:
        result = subprocess.run([compiler or EXE, "-list_strategies"],
                                capture_output=True, check=True, timeout=STRATEGY_LIST_TIMEOUT_S)
    except subprocess.TimeoutExpired as e:
        raise ToolError(f"{compiler or EXE} -list_strategies: timed out after {e.timeout} s") from e
    except subprocess.CalledProcessError as e:
        if compiler is None:
            raise
        detail = decode_output(e.stderr).strip() or f"exit status {e.returncode}"
        raise ToolError(f"{compiler} -list_strategies: {detail}") from e
    out = decode_output(result.stdout)
    return [line.split()[0] for line in out.splitlines() if line.strip()]


def infer_alone(row, args, disable, source_bytes):
    """One InvarGenT run on a program, with the strategies in `disable` off.
    Returns its verdict (accepts, rejects, timeout or killed), the time, the
    normalized signature of an accepted program, the strategies the run
    reached, the last line of a rejection, and any budget-limit hints the
    rejection printed."""
    name, flags = row[0], row[2].split()
    variant = ablation_variant_flags(disable)
    work = tempfile.mkdtemp(prefix="invargent-ablation-")
    try:
        with open(os.path.join(work, name + ".gadt"), "wb") as f:
            f.write(source_bytes)
        status, stdout, stderr, secs = run_split(
            [args.compiler or EXE] + ABLATION_FLAGS + variant
            + flags + [name + ".gadt"], args.infer_timeout, cwd=work)
        out = join_output(stdout, stderr)
        got = os.path.join(work, name + ".gadti")
        res = {"time": secs, "signature": None, "detail": "", "budget_hints": []}
        if status is None:
            res["verdict"] = "timeout"
        elif status < 0:
            # Killed by a signal, such as the system's memory limit: no verdict.
            res["verdict"] = "killed"
            res["detail"] = "signal %d" % -status
        elif status != 0:
            if args.compiler is not None:
                error = cli_option_error(stdout, stderr)
                if error is not None:
                    raise ToolError(f"{name}: {error}")
            res["verdict"] = "rejects"
            res["detail"] = rejection_detail(out)
            res["budget_hints"] = extract_budget_hints(out, strict=args.compiler is None)
        else:
            res["verdict"] = "accepts"
            res["signature"] = normalize(read_text(got)) if os.path.exists(got) else ""
        m = REACHED.search(out)
        # A run cut off by the time limit printed nothing: its reached set
        # is unknown.
        res["reached"] = None if m is None else [s for s in m.group(1).split(",") if s]
        return res
    finally:
        release_workdir(work, " ".join([name, *variant]), args)


def compare(base, other):
    """How a run with strategies off differs from the default run."""
    if other["verdict"] == "killed":
        return "killed"
    if other["verdict"] == base["verdict"]:
        if other["verdict"] == "accepts" and other["signature"] != base["signature"]:
            return "other type"
        return "same"
    return other["verdict"]


def load_average():
    return "%.1f" % os.getloadavg()[0] if hasattr(os, "getloadavg") else "?"


def load_average_line(load_start):
    return "load average (1 min): %s at the start, %s at the end, on %d cores" % (
        load_start, load_average(), os.cpu_count() or 0)


def snapshot_fixtures(rows):
    """Read every selected fixture once so runs and hashes see identical bytes."""
    sources = {}
    hashes = {}
    for row in rows:
        data, digest = read_fixture(row[0])
        sources[row[0]] = data
        hashes[row[0]] = digest
    return sources, hashes


def signature_sha256(signature):
    """SHA-256 of a normalized signature, or '' when there is no signature."""
    if signature is None:
        return ""
    return hashlib.sha256(signature.encode("utf-8")).hexdigest()


def run_ablation_jobs(pool, jobs, args, sources):
    futures = {pool.submit(infer_alone, row, args, disable, sources[row[0]]): key
               for key, (row, disable) in jobs.items()}
    done = {}
    try:
        for fut in concurrent.futures.as_completed(futures):
            done[futures[fut]] = fut.result()
    except ToolError:
        # The table is invalid. Let running cells finish, but skip queued ones.
        for fut in futures:
            fut.cancel()
        raise
    return done


def run_ablation_default(rows, args, sources, pool):
    """Step 1 of ablation: default run of every program, recording what it reached."""
    base = run_ablation_jobs(pool, {row[0]: (row, []) for row in rows}, args, sources)
    for row in rows:
        b = base[row[0]]
        print("%-40s %-8s %6.2fs reached %s" % (
            row[0], b["verdict"], b["time"],
            "unknown" if b["reached"] is None else ",".join(b["reached"]) or "-"),
            file=sys.stderr)
    return base


def print_reached_counts(rows, names, base):
    counts = {s: 0 for s in names}
    unknown = 0
    for row in rows:
        r = base[row[0]]["reached"]
        if r is None:
            unknown += 1
            continue
        for s in dict.fromkeys(r):
            counts[s] = counts.get(s, 0) + 1
    suffix = ", %d unknown" % unknown if unknown else ""
    print("Reached counts (%d programs%s):" % (len(rows), suffix), file=sys.stderr)
    reached_any = [(s, c) for s, c in counts.items() if c > 0]
    if reached_any:
        for s, c in reached_any:
            print("  %-24s %d" % (s, c), file=sys.stderr)
    else:
        print("  (none)", file=sys.stderr)


def reached_only(rows, args, tc):
    names = strategies(args.compiler)
    sources, hashes = snapshot_fixtures(rows)
    load_start = load_average()
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        base = run_ablation_default(rows, args, sources, pool)
    tc = tc + [load_average_line(load_start)]
    print_reached_counts(rows, names, base)
    write_reached(rows, names, base, args, tc, hashes=hashes)


def write_reached(rows, names, base, args, tc, hashes=None):
    os.makedirs(args.out, exist_ok=True)
    if hashes is None:
        hashes = {row[0]: fixture_sha256(row[0]) for row in rows}
    ablation_flags = " ".join(ABLATION_FLAGS)
    header = tc + [
        "strategies: " + ", ".join(names),
        "ablation_flags: " + ablation_flags,
        "limit: InvarGenT %d s per run, %d runs in parallel" % (args.infer_timeout, args.jobs),
        "InvarGenT runs alone, with `%s`: default-run verdicts, "
        "normalized signature hashes, and reached strategies without per-strategy "
        "ablation runs." % ablation_flags,
    ]
    path = os.path.join(args.out, "reached.csv")
    with open(path, "w", encoding="utf-8", newline="") as f:
        for l in header:
            f.write("# " + l + "\n")
        w = csv.writer(f)
        w.writerow(["program", "tier", "verdict", "time", "reached",
                    "signature_sha256", "detail", "flags", "fixture_sha256",
                    "tags"])
        for row in rows:
            b = base[row[0]]
            flags = normalize_flags(row[2])
            fhash = hashes[row[0]]
            tags = normalize_tags(row[3], program=row[0])
            # Sort and deduplicate so strategy declaration reordering across
            # revisions does not surface as a reached-set diff in compare.py.
            reached = ("unknown" if b["reached"] is None
                       else ",".join(sorted(set(b["reached"]))))
            w.writerow([row[0], row[1], b["verdict"], "%.2f" % b["time"],
                        reached, signature_sha256(b["signature"]),
                        b["detail"], flags, fhash, tags])
    print("Wrote %s" % path, file=sys.stderr)


def ablation(rows, args, tc):
    names = strategies(args.compiler)
    # Snapshot every fixture once so baseline, strategy runs, retries, and the
    # recorded fixture_sha256 all come from identical bytes.
    sources, hashes = snapshot_fixtures(rows)
    load_start = load_average()
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        # 1. The default run of every program, recording what it reached.
        base = run_ablation_default(rows, args, sources, pool)
        # 2. Each strategy off in turn. A program runs only with the strategies
        #    its default run reached: a switch the run never read cannot change
        #    it. With --ablation-full, it runs with all of them. A program whose
        #    default run timed out has no verdict to compare with, and is left out.
        pairs = {}
        for row in rows:
            reached = base[row[0]]["reached"]
            if base[row[0]]["verdict"] == "timeout":
                continue
            tried = names if args.ablation_full or reached is None else reached
            for s in tried:
                pairs[(row[0], s)] = (row, [s])
            if needs_no_cycles(row, reached, full=args.ablation_full):
                pairs[(row[0], NO_CYCLES_VARIANT)] = (row, [NO_CYCLES_VARIANT])
            pairs[(row[0], "all")] = (row, ["all"])
        off = run_ablation_jobs(pool, pairs, args, sources)
    single_pass = bool(getattr(args, "ablation_single_pass", False))
    # 3. Unless running in single-pass mode, run each differing cell once more,
    #    alone: the time limit is wall-clock, so a loaded machine can turn an
    #    answer into a timeout.
    by_name = {row[0]: row for row in rows}
    cells = {}
    for (name, s), r in off.items():
        outcome = compare(base[name], r)
        if not single_pass and outcome != "same":
            retry = infer_alone(by_name[name], args, [s], sources[name])
            again = compare(base[name], retry)
            if again != outcome:
                outcome = "unstable (%s, then %s)" % (outcome, again)
                if r["verdict"] in ("timeout", "killed") and retry["verdict"] == "rejects":
                    r = dict(
                        r,
                        detail=r["detail"] or retry["detail"],
                        budget_hints=retry["budget_hints"],
                    )
        cells[(name, s)] = (outcome, r)
    tc = tc + [load_average_line(load_start)]
    write_ablation(rows, names, base, cells, args, tc, hashes=hashes)


def write_ablation(rows, names, base, cells, args, tc, hashes=None):
    os.makedirs(args.out, exist_ok=True)
    if hashes is None:
        hashes = {row[0]: fixture_sha256(row[0]) for row in rows}
    single_pass = bool(getattr(args, "ablation_single_pass", False))
    if single_pass:
        mode = "single-pass-full" if args.ablation_full else "single-pass"
        cols = ABLATION_SINGLE_PASS_COLS
        csv_name = "ablation_single_pass.csv"
    else:
        mode = "full" if args.ablation_full else "reached"
        cols = ABLATION_REQUIRED_COLS
        csv_name = "ablation.csv"
    header = tc + [
        "strategies: " + ", ".join(names),
        "ablation_flags: " + " ".join(ABLATION_FLAGS),
        "ablation_mode: " + mode,
        "limit: InvarGenT %d s per run, %d runs in parallel" % (args.infer_timeout, args.jobs),
    ]
    if single_pass:
        header.append(
            "single-pass mode (`--ablation-single-pass`): each strategy cell ran once in "
            "parallel without serial retries; not a rechecked evaluation."
        )
    header.append(
        "InvarGenT runs alone, with `-no_check`: the question is what the search "
        "infers, and the checker's verdicts depend on the machine's load."
    )
    if not single_pass:
        header.append(
            "the time limit is wall-clock, so on a loaded machine a run can time out "
            "that would finish on a quiet one. Only verdicts and types are claimed; "
            "the times are not comparable across rows, nor with `results.md`."
        )
    header.append(
        "every strategy is switched off on every program (`--ablation-full`)."
        if args.ablation_full else
        "a program runs only with the strategies its default run reached; a "
        "switch the run never read cannot change it. A program whose default "
        "run times out has no verdict to compare with, and is not ablated."
    )
    path = os.path.join(args.out, csv_name)
    with open(path, "w", encoding="utf-8", newline="") as f:
        for l in header:
            f.write("# " + l + "\n")
        w = csv.writer(f)
        w.writerow(list(cols))
        for row in rows:
            b = base[row[0]]
            flags = normalize_flags(row[2])
            fhash = hashes[row[0]]
            tags = normalize_tags(row[3], program=row[0])
            none_sig = [signature_sha256(b["signature"])] if single_pass else []
            w.writerow([row[0], row[1], "none", b["verdict"], "%.2f" % b["time"],
                        b["verdict"], "%.2f" % b["time"]] + none_sig + [
                        "reached: " + ("unknown" if b["reached"] is None
                                       else ",".join(b["reached"])),
                        format_budget_hints(b["budget_hints"]),
                        flags, fhash, tags])
            for s in names + [NO_CYCLES_VARIANT, "all"]:
                if (row[0], s) in cells:
                    outcome, r = cells[(row[0], s)]
                    cell_sig = [signature_sha256(r["signature"])] if single_pass else []
                    w.writerow([row[0], row[1], s, outcome, "%.2f" % r["time"],
                                b["verdict"], "%.2f" % b["time"]] + cell_sig + [
                                r["detail"],
                                format_budget_hints(r["budget_hints"]),
                                flags, fhash, tags])
    if single_pass:
        print("Wrote %s" % path, file=sys.stderr)
    else:
        render_ablation(args.out, header)


ABLATION_REQUIRED_COLS = (
    "program", "tier", "strategy", "outcome", "time",
    "baseline", "baseline_time", "detail", "budget_hints",
    "flags", "fixture_sha256", "tags",
)
ABLATION_SINGLE_PASS_COLS = (
    "program", "tier", "strategy", "outcome", "time",
    "baseline", "baseline_time", "signature_sha256", "detail",
    "budget_hints", "flags", "fixture_sha256", "tags",
)
SINGLE_PASS_ABLATION_MODES = frozenset({"single-pass", "single-pass-full"})
ABLATION_RECHECK_RE = re.compile(r"^recheck\b[^:]*:")
PRESERVING_RECHECK = "recheck (`--recheck`): [preserves first_outcome] "
ABLATION_REQUIRED_META = (
    "invargent", "compiler_sha256", "profile", "box", "strategies", "ablation_flags",
    "ablation_mode", "limit",
)


def duplicate_columns(fieldnames):
    seen, dups = set(), []
    for name in fieldnames:
        if name in seen and name not in dups:
            dups.append(name)
        seen.add(name)
    return dups


def verify_ablation_inputs(path, by_name):
    """Verify every recorded input of ablation.csv before building, running,
    or writing anything. Returns (csv_header, records, names, sources, hashes,
    infer_timeout, ablation_full) or exits. ablation_full is true when the
    header records `ablation_mode: full`."""
    if not os.path.exists(path):
        sys.exit("%s: file not found" % path)
    csv_header, fieldnames, records = read_csv_with_header(path)
    errors = []
    dups = duplicate_columns(fieldnames)
    if dups:
        errors.append("duplicate CSV columns: %s" % ", ".join(dups))
    missing_cols = [c for c in ABLATION_REQUIRED_COLS if c not in fieldnames]
    if missing_cols:
        errors.append("missing CSV columns: %s" % ", ".join(missing_cols))
    # Match gen_numbers.load_ablation. Recreating a lost column or header
    # would make an incomplete history look intact on the next pass.
    rechecks = [h.strip() for h in csv_header if ABLATION_RECHECK_RE.match(h.strip())]
    if bool(rechecks) != ("first_outcome" in fieldnames):
        errors.append("'# recheck' header and 'first_outcome' column must occur together")
    if any(not h.startswith(PRESERVING_RECHECK) for h in rechecks[1:]):
        errors.append("a pass after the first may have overwritten first_outcome")
    if not records:
        errors.append("no rows recorded")
    meta = {}
    if not csv_header:
        errors.append("missing `#` provenance header")
    else:
        try:
            meta = parse_header_meta(csv_header)
        except ValueError as e:
            errors.append(str(e))
        missing_meta = [k for k in ABLATION_REQUIRED_META if not meta.get(k)]
        if missing_meta:
            errors.append("missing provenance header keys: %s" % ", ".join(missing_meta))
    cur_rev = invargent_rev(
        exclude_paths=output_artifact_paths(
            os.path.dirname(path), ("ablation.csv", "ablation.md"),
        ),
    )
    # The compiler_sha256 check below holds a recheck to the binary of the first run,
    # whether or not that binary came from this commit.
    if meta.get("invargent") and meta["invargent"].removesuffix(UNVERIFIED_REV) != cur_rev:
        errors.append("compiler revision mismatch: recorded %r, current %r"
                      % (meta["invargent"], cur_rev))
    elif cur_rev == UNKNOWN_REV:
        errors.append("compiler revision unknown: --recheck needs a Git checkout "
                      "of the recorded commit")
    if meta.get("profile", MEASURED_PROFILE) != MEASURED_PROFILE:
        errors.append("profile mismatch: recorded %r, a recheck runs a %s build"
                      % (meta["profile"], MEASURED_PROFILE))
    cur_box = current_box()
    if meta.get("box") and normalize_box(meta["box"]) != normalize_box(cur_box):
        errors.append("box mismatch: recorded %r, current %r"
                      % (meta["box"], cur_box))
    cur_ablation_flags = " ".join(ABLATION_FLAGS)
    if meta.get("ablation_flags") and meta["ablation_flags"] != cur_ablation_flags:
        errors.append("ablation_flags mismatch: recorded %r, current %r"
                      % (meta["ablation_flags"], cur_ablation_flags))
    ablation_full = False
    if meta.get("ablation_mode"):
        if meta["ablation_mode"] in SINGLE_PASS_ABLATION_MODES:
            errors.append(
                "single-pass ablation output (%r) cannot be --recheck'd"
                % meta["ablation_mode"]
            )
        elif meta["ablation_mode"] == "full":
            ablation_full = True
        elif meta["ablation_mode"] != "reached":
            errors.append("unrecognized ablation_mode header: %r" % meta["ablation_mode"])
    infer_timeout = None
    if meta.get("limit"):
        m = re.match(r"^InvarGenT (\d+) s\b", meta["limit"])
        if m:
            infer_timeout = int(m.group(1))
        else:
            errors.append("unrecognized limit header: %r" % meta["limit"])
    sources = {}
    hashes = {}
    if not missing_cols and not dups:
        seen_flag_err = set()
        seen_hash_err = set()
        seen_tag_err = set()
        seen_missing_prog = set()
        for r in records:
            if None in r or any(v is None for v in r.values()):
                errors.append("malformed CSV row for %r" % (r.get("program") or "?"))
                continue
            prog = r["program"]
            if prog not in by_name:
                if prog not in seen_missing_prog:
                    seen_missing_prog.add(prog)
                    errors.append("program %r is no longer in bench/programs.tsv" % prog)
                continue
            src = os.path.join(EXAMPLES, prog + ".gadt")
            if prog not in hashes:
                if not os.path.exists(src):
                    if prog not in seen_hash_err:
                        seen_hash_err.add(prog)
                        errors.append("fixture %r is missing from examples/" % prog)
                    continue
                data, digest = read_fixture(prog)
                sources[prog] = data
                hashes[prog] = digest
            cur_flags = normalize_flags(by_name[prog][2])
            rec_flags = r.get("flags") or ""
            if rec_flags != cur_flags and (prog, rec_flags) not in seen_flag_err:
                seen_flag_err.add((prog, rec_flags))
                errors.append("flags mismatch for %r: recorded %r, current %r"
                              % (prog, rec_flags, cur_flags))
            cur_tags = normalize_tags(by_name[prog][3], program=prog)
            rec_tags = r.get("tags") or ""
            if rec_tags != cur_tags and (prog, rec_tags) not in seen_tag_err:
                seen_tag_err.add((prog, rec_tags))
                errors.append("tags mismatch for %r: recorded %r, current %r"
                              % (prog, rec_tags, cur_tags))
            rec_hash = r.get("fixture_sha256") or ""
            if rec_hash != hashes[prog] and (prog, rec_hash) not in seen_hash_err:
                seen_hash_err.add((prog, rec_hash))
                errors.append("fixture_sha256 mismatch for %r: recorded %r, current %r"
                              % (prog, rec_hash, hashes[prog]))
    if errors:
        sys.exit("Cannot --recheck %s; re-run --ablation instead:\n- %s"
                 % (path, "\n- ".join(errors)))
    # Require the already-built binary and verify its hash before executing it.
    if not os.path.exists(EXE):
        sys.exit("Cannot --recheck %s: %s is missing; build it first or re-run --ablation"
                 % (path, EXE))
    cur_bin = file_sha256(EXE)
    if meta["compiler_sha256"] != cur_bin:
        sys.exit("Cannot --recheck %s; re-run --ablation instead:\n"
                 "- compiler_sha256 mismatch: recorded %r, current %r"
                 % (path, meta["compiler_sha256"], cur_bin))
    prepare_compiler(build=False)
    recorded_strats = [s.strip() for s in meta["strategies"].split(",") if s.strip()]
    try:
        names = strategies()
    except ToolError as e:
        sys.exit(f"Cannot --recheck {path}: {e}")
    if recorded_strats != names:
        sys.exit("Cannot --recheck %s; re-run --ablation instead:\n"
                 "- strategy registry mismatch: recorded %r, current %r"
                 % (path, recorded_strats, names))
    return csv_header, records, names, sources, hashes, infer_timeout, ablation_full


def recheck_timeouts(args):
    """Rerun timed-out cells and add strategy cells for recovered defaults."""
    path = os.path.join(args.out, "ablation.csv")
    by_name = {fields[0]: fields for fields in one_search(load_programs())}
    prior_header, records, names, sources, hashes, infer_timeout, ablation_full = (
        verify_ablation_inputs(path, by_name)
    )
    args.infer_timeout = infer_timeout
    timed_out = lambda r: any(w in r["outcome"] or r["baseline"] == w
                              for w in ("timeout", "killed"))
    programs = []
    for r in records:
        if timed_out(r) and r["program"] not in programs:
            programs.append(r["program"])
    load_start = load_average()
    reruns = 0
    new_cells = 0
    for name in programs:
        row = by_name[name]
        # The default run again, for the signature the rechecked cells are
        # compared with.
        base = infer_alone(row, args, [], sources[name])
        none_rerun = False
        for r in records:
            if r["program"] != name or not timed_out(r):
                continue
            # A default run that times out again leaves nothing to compare
            # with: the program is not ablated, and its cells are not rerun.
            if base["verdict"] in ("timeout", "killed") and r["strategy"] != "none":
                continue
            reruns += 1
            if r["strategy"] == "none":
                again, outcome = base, base["verdict"]
                none_rerun = True
            else:
                again = infer_alone(row, args, [r["strategy"]], sources[name])
                outcome = compare(base, again)
            print("%-40s %-22s %s -> %s" % (name, r["strategy"], r["outcome"], outcome),
                  file=sys.stderr)
            if not r.get("first_outcome"):
                r["first_outcome"] = r["outcome"]
            r["outcome"] = outcome
            r["time"] = "%.2f" % again["time"]
            r["budget_hints"] = format_budget_hints(again["budget_hints"])
            if r["strategy"] == "none":
                r["baseline"] = outcome
                r["baseline_time"] = "%.2f" % base["time"]
                r["detail"] = "reached: " + ("unknown" if base["reached"] is None
                                             else ",".join(base["reached"]))
            else:
                r["detail"] = again["detail"]
        if base["verdict"] in ("timeout", "killed"):
            continue
        for r in records:
            if r["program"] == name:
                r["baseline"] = base["verdict"]
                if none_rerun:
                    r["baseline_time"] = "%.2f" % base["time"]
        # A default run that finishes now, where it timed out before, has no
        # strategy cells yet: run the strategies it reached, and all of them.
        if not any(r["program"] == name and r["strategy"] != "none" for r in records):
            at = max(i for i, r in enumerate(records) if r["program"] == name)
            norm = normalize_flags(row[2])
            fhash = hashes[name]
            tags = normalize_tags(row[3], program=name)
            variants = list(names if ablation_full or base["reached"] is None else base["reached"])
            if needs_no_cycles(row, base["reached"], full=ablation_full):
                variants.append(NO_CYCLES_VARIANT)
            variants.append("all")
            for s in variants:
                again = infer_alone(row, args, [s], sources[name])
                new_cells += 1
                at += 1
                records.insert(at, {
                    "program": name, "tier": row[1], "strategy": s,
                    "outcome": compare(base, again), "time": "%.2f" % again["time"],
                    "baseline": base["verdict"], "baseline_time": "%.2f" % base["time"],
                    "detail": again["detail"],
                    "budget_hints": format_budget_hints(again["budget_hints"]),
                    "first_outcome": "not run",
                    "flags": norm, "fixture_sha256": fhash, "tags": tags})
    header = prior_header + [
        PRESERVING_RECHECK +
        "serial pass (timeout reruns=%d, new cells=%d) on %s (box %s); "
        "load average %s at the start, %s at the end"
        % (reruns, new_cells, datetime.datetime.now().isoformat(timespec="seconds"),
           current_box(), load_start, load_average())]
    fields = ["program", "tier", "strategy", "outcome", "time", "baseline",
              "baseline_time", "detail", "budget_hints", "first_outcome", "flags",
              "fixture_sha256", "tags"]
    with open(path, "w", encoding="utf-8", newline="") as f:
        for l in header:
            f.write("# " + l + "\n")
        w = csv.DictWriter(f, fieldnames=fields, extrasaction="ignore")
        w.writeheader()
        for r in records:
            w.writerow(r)
    render_ablation(args.out, header)


def ablation_header(out):
    """The header lines of ablation.csv (or legacy ablation.md) for --ablation-render."""
    csv_path = os.path.join(out, "ablation.csv")
    if os.path.exists(csv_path):
        header, _, _ = read_csv_with_header(csv_path)
        if header:
            return header
    lines = []
    with open(os.path.join(out, "ablation.md"), encoding="utf-8") as f:
        for line in f:
            if line.startswith("- "):
                lines.append(line[2:].rstrip("\n"))
            elif lines:
                break
    return lines


def recorded_strategies(header):
    """The strategy list recorded in an ablation.md header, or None for older runs."""
    for line in header:
        if line.startswith("strategies: "):
            return split_strategies(line[len("strategies: "):])
    return None


def split_strategies(value):
    return [s.strip() for s in value.split(",") if s.strip()]


# Paths whose uncommitted edits change the compiler, harness, or evaluated
# corpus. `bench/results` holds generated outputs (including `ablation.csv`
# immediately verified by `--recheck`) and is excluded so writing results does
# not mark subsequent runs dirty.
REV_STATUS_PATHSPECS = (
    "dune",
    "dune-project",
    "src",
    "bench",
    "examples",
    ":(exclude)bench/results",
)


def output_artifact_paths(out_dir, filenames):
    """Paths of the generated output files for one run under `out_dir`."""
    return tuple(os.path.join(out_dir, name) for name in filenames)


def _path_variants(path):
    """Yield the unfollowed path, intermediate symlink targets, and realpath.

    This walk follows links from the proposed output. The protected-tree
    scan also finds links from a protected input tree to an output outside
    the checkout.
    """
    seen = set()
    cur = path
    for _ in range(40):
        parent_raw, name = os.path.split(cur)
        if name in ("", ".", ".."):
            break
        candidate = os.path.join(os.path.realpath(parent_raw or "."), name)
        if candidate in seen:
            break
        seen.add(candidate)
        yield candidate
        if not os.path.islink(candidate):
            break
        link_target = os.readlink(candidate)
        cur = (link_target if os.path.isabs(link_target)
               else os.path.join(os.path.dirname(candidate), link_target))
    resolved = os.path.realpath(path)
    if resolved not in seen:
        yield resolved


def _ancestors_hit_dir(path, directory):
    """Whether `path` or any ancestor directory refers to `directory`."""
    dir_exists = os.path.exists(directory)
    cur = path
    while True:
        if dir_exists and os.path.exists(cur):
            try:
                if os.path.samefile(cur, directory):
                    return True
            except OSError:
                pass
        parent = os.path.dirname(cur)
        if parent == cur:
            break
        cur = parent
    try:
        rel = os.path.relpath(path, os.path.realpath(directory))
    except ValueError:
        return False
    return rel != ".." and not rel.startswith(".." + os.sep)


def _aliases_file(out_path, input_path):
    """Whether writing `out_path` would overwrite `input_path`."""
    in_real = os.path.realpath(input_path)
    for candidate in _path_variants(out_path):
        if candidate == in_real:
            return True
        if os.path.exists(candidate) and os.path.exists(in_real):
            try:
                if os.path.samefile(candidate, in_real):
                    return True
            except OSError:
                pass
    return False


def _expand_protected_trees(protected_dirs):
    """Expand `protected_dirs` with resolved targets of symlinks inside them.

    Returns `(dirs, files)` covering every protected directory, every resolved
    symlinked directory reachable from those trees, and the resolved target of
    every non-directory symlink inside them.
    """
    dirs = []
    files = []
    seen_dirs = set()
    stack = []
    for tree in protected_dirs:
        dirs.append(tree)
        real_tree = os.path.realpath(tree)
        if real_tree != tree:
            dirs.append(real_tree)
        if os.path.isdir(real_tree):
            stack.append(real_tree)
    while stack:
        cur = stack.pop()
        try:
            st = os.stat(cur)
        except OSError:
            continue
        key = (st.st_dev, st.st_ino)
        if key in seen_dirs:
            continue
        seen_dirs.add(key)
        try:
            with os.scandir(cur) as entries:
                for entry in entries:
                    if entry.is_symlink():
                        target = os.path.realpath(entry.path)
                        if os.path.isdir(target):
                            dirs.append(target)
                            stack.append(target)
                        else:
                            files.append(target)
                    elif entry.is_dir(follow_symlinks=False):
                        stack.append(entry.path)
        except OSError:
            continue
    return dirs, files


def _check_output_collision(out_path, inputs, exp_dirs, exp_files):
    for candidate in _path_variants(out_path):
        try:
            st = os.lstat(candidate)
        except OSError:
            st = None
        if st is not None and not stat.S_ISDIR(st.st_mode) and st.st_nlink > 1:
            return f"multiply linked file ({candidate})"
        for tree in exp_dirs:
            if _ancestors_hit_dir(candidate, tree):
                return tree
    for inp in (*inputs, *exp_files):
        if _aliases_file(out_path, inp):
            return inp
    return None


def find_output_collision(out_path, *, inputs=(), protected_dirs=()):
    """Return a conflicting input or reason if writing `out_path` is unsafe, else None.

    Checks the supplied path's ancestry, intermediate symlink hops, and resolved
    destination using filesystem identity (`os.path.samefile`) against `inputs`,
    `protected_dirs`, and the resolved targets of symlinks inside `protected_dirs`,
    and refuses multiply linked non-directory files (`st_nlink > 1`).
    """
    exp_dirs, exp_files = _expand_protected_trees(protected_dirs)
    return _check_output_collision(out_path, inputs, exp_dirs, exp_files)


def find_any_output_collision(output_paths, *, inputs=(), protected_dirs=()):
    """Return `(out_path, reason)` for the first unsafe path in `output_paths`, else None."""
    exp_dirs, exp_files = _expand_protected_trees(protected_dirs)
    for out_path in output_paths:
        reason = _check_output_collision(out_path, inputs, exp_dirs, exp_files)
        if reason is not None:
            return out_path, reason
    return None


def _repo_relpath(path):
    parent_raw, name = os.path.split(path)
    if name in ("", ".", ".."):
        return None
    root = os.path.realpath(ROOT)
    # Resolve the parent directory before joining `name` so a symlink followed
    # by `..` resolves in OS traversal order while a leaf symlink is not followed.
    parent = os.path.realpath(parent_raw or ".")
    target = os.path.join(parent, name)
    if os.path.islink(target):
        return None
    try:
        rel = os.path.relpath(target, root)
    except ValueError:
        return None
    if rel in (".", "..") or rel.startswith(".." + os.sep):
        return None
    return rel.replace(os.sep, "/")


UNKNOWN_REV = "unknown"
# Ends a recorded revision whose compiler the script ran without building it. The
# commit still names the fixtures and the scripts. A reader that needs a compiler's
# commit compares the whole line, and so refuses this one.
UNVERIFIED_REV = " (compiler not verified: --no-build)"


def git_repo_root(start):
    """Locate the Git checkout that encloses the path `start`."""
    cur = start.resolve()
    for cand in (cur, *cur.parents):
        if (cand / ".git").exists():
            return cand
    return cur


def git_history_root(start):
    """The directory to run git in. Read no file of the tree there: a sandbox would not see it.

    Dune hides the checkout from its sandboxes behind an empty .git file, which no checkout has,
    and names the source tree in DUNE_SOURCEROOT. `dune exec` sets that variable too, so it
    counts only behind such a file."""
    root = git_repo_root(start)
    marker = root / ".git"
    if marker.is_file() and marker.stat().st_size == 0 and "DUNE_SOURCEROOT" in os.environ:
        return git_repo_root(Path(os.environ["DUNE_SOURCEROOT"]))
    return root


def invargent_rev(exclude_paths=()):
    """The commit string written to the header of results.md and ablation.md,
    or UNKNOWN_REV when ROOT is not the top level of a Git checkout."""
    pathspecs = list(REV_STATUS_PATHSPECS)
    for path in exclude_paths:
        rel = _repo_relpath(path)
        if rel is not None:
            pathspecs.append(":(literal,exclude)" + rel)
    # Name the repository instead of letting Git search for one: an unpacked
    # artifact may sit inside an unrelated repository.
    env = dict(os.environ, GIT_DIR=".git", GIT_WORK_TREE=".")
    git = lambda *a: subprocess.run(["git", *a], cwd=ROOT, env=env,
                                    capture_output=True)
    try:
        head = git("rev-parse", "HEAD")
    except FileNotFoundError:
        return UNKNOWN_REV
    if head.returncode != 0:
        return UNKNOWN_REV
    # Only whether status printed anything matters, so filenames stay raw bytes.
    status = git("status", "--porcelain", "--untracked-files=normal", "--",
                 *pathspecs)
    dirty = status.returncode != 0 or bool(status.stdout.strip())
    return decode_output(head.stdout.strip()) + (
        " (uncommitted changes)" if dirty else "")


def header_matches_head(header, *, exclude_paths=()):
    """Whether the header's invargent commit matches the current checkout.
    Two unknown revisions do not match: they may name different trees."""
    rev = next((l[len("invargent: "):].strip() for l in header
                if l.startswith("invargent: ")), None)
    return rev != UNKNOWN_REV and rev == invargent_rev(exclude_paths=exclude_paths)


def render_ablation(out_dir, header):
    """Write ablation.md from ablation.csv. The header lines name the commit,
    the machine and the limits of the run that wrote the CSV."""
    try:
        meta = parse_header_meta(header)
    except ValueError as e:
        sys.exit("Cannot render ablation report: %s" % e)
    if meta.get("ablation_mode") in SINGLE_PASS_ABLATION_MODES:
        sys.exit(
            "Cannot --ablation-render single-pass ablation output (%r); "
            "re-run --ablation instead" % meta["ablation_mode"]
        )
    # The strategies of the run are those its CSV names; the binary, when
    # built, adds its descriptions and the strategies no program reached.
    try:
        listing = decode_output(
            subprocess.run([EXE, "-list_strategies"], capture_output=True,
                           timeout=STRATEGY_LIST_TIMEOUT_S).stdout
        ).splitlines()
    except (OSError, subprocess.TimeoutExpired):
        listing = []
    doc = dict(l.split(None, 1) for l in listing if l.strip())
    names = []
    progs, tier, base, cells = [], {}, {}, {}
    _, _, csv_rows = read_csv_with_header(os.path.join(out_dir, "ablation.csv"))
    for r in csv_rows:
        if r["strategy"] == "none":
            progs.append(r["program"])
            tier[r["program"]] = r["tier"]
            reached = r["detail"][len("reached: "):]
            base[r["program"]] = {
                "verdict": r["outcome"], "time": float(r["time"]),
                "reached": None if reached == "unknown"
                else [s for s in reached.split(",") if s]}
        else:
            if r["strategy"] not in (NO_CYCLES_VARIANT, "all") and r["strategy"] not in names:
                names.append(r["strategy"])
            first = r.get("first_outcome") or ""
            cells[(r["program"], r["strategy"])] = r["outcome"] + (
                "" if not first else ", rechecked" if first == r["outcome"]
                else ", not run in the initial ablation" if first == "not run"
                else ", rechecked: first %s" % first)
    # A program whose default run times out has no verdict to compare with,
    # so it is outside the ablation.
    for p in progs:
        if base[p]["reached"]:
            names += [s for s in base[p]["reached"] if s not in names]
    # Use the registry recorded for the run. An older CSV without one keeps
    # only the strategies it observed when the binary has since moved on,
    # rather than reporting newer switches as unreached.
    recorded = recorded_strategies(header)
    if recorded is not None:
        names = recorded + [s for s in names if s not in recorded]
    elif header_matches_head(
        header,
        exclude_paths=output_artifact_paths(out_dir, ("ablation.csv", "ablation.md")),
    ):
        names = list(doc) + [s for s in names if s not in doc]
    else:
        print("Warning: ablation.csv has no recorded strategy list and comes "
              "from another or an unknown commit; omitting strategies not present in the CSV.",
              file=sys.stderr)
        names = [s for s in doc if s in names] + [s for s in names if s not in doc]
    outside = [p for p in progs if base[p]["verdict"] in ("timeout", "killed")]
    progs = [p for p in progs if p not in outside]
    has_no_cycles = any((p, NO_CYCLES_VARIANT) in cells for p in progs)
    extra = ([NO_CYCLES_VARIANT] if has_no_cycles else []) + ["all"]
    changed_cell = lambda p, s: not cells.get((p, s), "same").startswith(("same", "killed"))
    # The programs whose default run consulted each strategy; a default run
    # cut off by the time limit counts for every strategy.
    reached = {s: [p for p in progs if base[p]["reached"] is None
                   or s in base[p]["reached"]] for s in names}
    changed = {s: [p for p in progs if changed_cell(p, s)] for s in names + extra}
    needs = {p: [s for s in names if changed_cell(p, s)] for p in progs}
    affected = [p for p in progs if needs[p] or any(changed_cell(p, v) for v in extra)]
    # A killed run gives no verdict: such a program is not counted unchanged.
    killed_cell = lambda p, s: cells.get((p, s), "").startswith("killed")
    inconclusive = [p for p in progs
                    if any(killed_cell(p, s) for s in names + extra)]
    any_killed = bool(inconclusive)
    out = ["# Ablation of the proposal strategies", ""]
    out += ["Generated by `bench/evaluate.py --ablation`. Toolchain and machine:", ""]
    out += ["- " + l for l in header] + [""]
    out += ["Each run switches one strategy off (`invargent -disable <name>`) and is "
            "compared with the default run of the same program, not with the "
            "`.gadti.target`. `other type`: accepted with a different signature. "
            "`rejects`, `timeout`, `accepts`: the verdict changed to this. A cell that "
            "changed is run a second time alone; `unstable` means the two runs "
            "disagree. The `all` row switches every strategy off at once, which also "
            "shows the rows where two strategies cover for each other."
            + (" The `no_cycles` row switches the `Cycles` plugin off (`-no_cycles`) on "
               "programs tagged `cyclic` in `programs.tsv` or reaching a cyclic strategy "
               "(all programs under `--ablation-full`)." if has_no_cycles else ""), "",
            "`guard_erasure` gates certification of source `assert false` arms "
            "and the associated comparison and call proposals. Switches nest. "
            "`complement_proofs` collects "
            "the guard bands and the ambiguous comparisons, so without it "
            "`boundary_probes` and the call proposals have nothing to work on, and "
            "its row includes theirs. Inside numeric abduction, `fixed_for_retry` "
            "re-runs abduction with fixed constants, and that retry can itself use "
            "`unsplit_retry` and `keep_discarded_retry`. A program that needs "
            "either of those only inside the `fixed_for` retry also changes in the "
            "`fixed_for_retry` row. The widening window of `Invariants.solve` "
            "(`disj_step.(5)`) is not switched. The "
            "times of the cyclic-value rows include the check of each tight opening "
            "the search exports (#44, `NumS.instance_opening`), which is part of "
            "those strategies, not a strategy of its own.", ""]
    # Per tier: how many programs give the same verdict and type with every
    # strategy off, one at a time and all at once.
    out += ["## Summary by tier", "",
            "| tier | programs | default run times out: not ablated | ablated "
            "| unchanged across ablations | changed in any ablation |"
            + (" a run was killed |" if any_killed else ""),
            "|---|---|---|---|---|---|" + ("---|" if any_killed else "")]
    for t in ["dsolve", "gadt", "sprint", "all"]:
        ps = [p for p in progs if t == "all" or tier[p] == t]
        off = [p for p in outside if t == "all" or tier[p] == t]
        if not ps and not off:
            continue
        hit = [p for p in ps if p in affected]
        open_ = [p for p in ps if p in inconclusive and p not in affected]
        out.append("| %s | %d | %d | %d | %d | %d |" % (
            t, len(ps) + len(off), len(off), len(ps),
            len(ps) - len(hit) - len(open_), len(hit))
            + (" %d |" % len(open_) if any_killed else ""))
    out += ["", "A program is unchanged when its verdict and its inferred type are the "
            "same with each strategy off in turn"
            + (", with `-no_cycles` when tested," if has_no_cycles else "")
            + " and with all of them off at once. "
            "A program whose default run times out has no verdict to compare with, "
            "so it is outside the ablation"
            + (": " + ", ".join("%s (%s)" % (p, tier[p]) for p in outside)
               if outside else "") + ".", ""]
    out += ["## Strategies", "",
            "| strategy | what it proposes | programs reaching it | programs changed | changes |",
            "|---|---|---|---|---|"]
    variant_doc = {
        NO_CYCLES_VARIANT: "disable the Cycles plugin (-no_cycles)",
        "all": "every strategy off",
    }
    for s in names + extra:
        if s in reached:
            tested = len(reached[s])
        elif s == NO_CYCLES_VARIANT:
            tested = sum((p, NO_CYCLES_VARIANT) in cells for p in progs)
        else:
            tested = len(progs)
        strat_cells = [
            s,
            doc.get(s, variant_doc.get(s, "")).strip(),
            str(tested),
            str(len(changed[s])),
            ", ".join("%s (%s)" % (p, cells[(p, s)]) for p in changed[s]),
        ]
        out.append(markdown_row(markdown_cell(c) for c in strat_cells))
    # A killed run has no verdict: its strategy is not shown to be unneeded.
    unused = [s for s in names if reached[s] and not changed[s]
              and not any(killed_cell(p, s) for p in progs)]
    unreached = [s for s in names if not reached[s]]
    out += ["", "**Needed by no program:** " + (", ".join(unused) if unused else "none")
            + ". These are reached by some program, and switching any one of them off "
            "changes no row.", "",
            "**Reached by no program:** " + (", ".join(unreached) if unreached else "none")
            + ".", ""]
    prog_head = ["program", "tier", "default run", "time (s)", "strategies it needs"]
    if has_no_cycles:
        prog_head.append(NO_CYCLES_VARIANT)
    prog_head.append("all off")
    out += ["## Programs that change", "",
            markdown_row(prog_head),
            "|" + "---|" * len(prog_head)]
    for p in affected:
        prog_cells = [
            p, tier[p], base[p]["verdict"], "%.2f" % base[p]["time"],
            ", ".join("%s (%s)" % (s, cells[(p, s)]) for s in needs[p]) or "none",
        ]
        if has_no_cycles:
            prog_cells.append(cells.get((p, NO_CYCLES_VARIANT), ""))
        prog_cells.append(cells.get((p, "all"), "same"))
        out.append(markdown_row(markdown_cell(c) for c in prog_cells))
    out += ["", "Programs not listed give the same verdict and type with every "
            "strategy off, one at a time"
            + (", with `-no_cycles` when tested," if has_no_cycles else "")
            + " and all at once.", ""]
    with open(os.path.join(out_dir, "ablation.md"), "w", encoding="utf-8") as f:
        f.write("\n".join(out))
    print("Wrote %s/ablation.{csv,md}" % out_dir, file=sys.stderr)


def compiler_profile(compiler):
    """The Dune profile `compiler` says it was built with. "unknown" when it does
    not say, as any compiler older than -build_profile."""
    if not os.path.exists(compiler):
        return "missing"
    try:
        # Elsewhere than the caller's directory: a supplied program that ignores
        # the option may write files.
        with tempfile.TemporaryDirectory() as work:
            proc = subprocess.run([os.path.abspath(compiler), "-build_profile"], cwd=work,
                                  capture_output=True, timeout=30)
    except (OSError, subprocess.TimeoutExpired):
        return "unknown"
    name = decode_output(proc.stdout).strip()
    return name if proc.returncode == 0 and re.fullmatch(r"[\w-]+", name) else "unknown"


# What dune 3.24 prints when it finds the build lock taken, before it exits with 1.
DUNE_LOCKED = b"Another Dune instance is currently running"
DUNE_RETRY_SECONDS = 2


def dune_build_command(*targets, root=None, build_dir=None, profile=None):
    root = ROOT if root is None else root
    return ["dune", "build", *([] if profile is None else ["--profile", profile]),
            "--root", str(root), "--build-dir",
            os.path.join(root, "_build") if build_dir is None else str(build_dir), *targets]


def dune_build(*targets, root=None, build_dir=None, profile=None, lock_wait=0, check=False,
               **options):
    """Build `targets` of the tree `root` into `build_dir`, by default its _build.

    A script that runs an executable it built must build it with this. DUNE_BUILD_DIR
    and a Dune workspace in a parent directory each send the output of a plain `dune build`
    elsewhere, and the script would then run a stale executable.

    Dune stops at once when another dune holds the lock on `build_dir`. With
    `lock_wait`, this repeats the build for that many seconds while the lock is
    held. Dune's errors then go to stderr after the last attempt."""
    root = ROOT if root is None else root
    command = dune_build_command(*targets, root=root, build_dir=build_dir, profile=profile)
    if not lock_wait:
        return subprocess.run(command, cwd=root, check=check, **options)
    deadline = time.monotonic() + lock_wait
    waiting = False
    while True:
        proc = subprocess.run(command, cwd=root, stderr=subprocess.PIPE, **options)
        if proc.returncode == 0 or DUNE_LOCKED not in proc.stderr:
            break
        if not waiting:
            print(f"Another dune holds the build lock; waiting up to {lock_wait} s",
                  file=sys.stderr, flush=True)
            waiting = True
        time.sleep(max(0, min(DUNE_RETRY_SECONDS, deadline - time.monotonic())))
        # No build starts after the deadline, even if the lock is free by then.
        if time.monotonic() >= deadline:
            break
    sys.stderr.write(proc.stderr.decode(errors="replace"))
    if check:
        proc.check_returncode()
    return proc


def prepare_compiler(build=True):
    """Build EXE unless told not to, and exit unless it is a release build.

    The artifact's compiler can be older than -build_profile. One that was just
    built may therefore stay silent, and its tables record "unknown"."""
    parent = os.path.dirname(MEASURED_BUILD_DIR)
    measured = dict(build_dir=MEASURED_BUILD_DIR, profile=MEASURED_PROFILE)
    if build:
        # Dune does not create the parent of a build directory outside its default
        # one, and a checkout that was never built has no _build.
        os.makedirs(parent, exist_ok=True)
        dune_build("src/Main.exe", **measured, check=True)
    profile = compiler_profile(EXE)
    if profile != MEASURED_PROFILE and not (build and profile == "unknown"):
        sys.exit("%s: expected a %s build, found profile %r; build it with `mkdir -p %s && %s`"
                 % (EXE, MEASURED_PROFILE, profile, shlex.quote(parent),
                    shlex.join(dune_build_command("src/Main.exe", **measured))))


def toolchain(solvers=None, *, compiler=None, revision=None, ocaml_version=None,
              profile=None, exclude_paths=(), built=True):
    """The provenance lines of a table. Pass `profile` for a compiler that was just
    built from a revision without -build_profile. Without a `revision`, the compiler
    is credited to the checkout's, so say when it was not `built` from it."""
    compiler = EXE if compiler is None else compiler
    if revision is None:
        revision = invargent_rev(exclude_paths=exclude_paths)
        if not built and revision != UNKNOWN_REV:
            revision += UNVERIFIED_REV
    if ocaml_version is None:
        ocaml_version = first_line(["ocamlfind", "ocamlopt", "-version"])
    cpu = "?"
    if sys.platform == "darwin":
        cpu = first_line(["sysctl", "-n", "machdep.cpu.brand_string"])
    elif os.path.exists("/proc/cpuinfo"):
        m = re.search(r"model name\s*:\s*(.*)", read_text("/proc/cpuinfo"))
        cpu = m.group(1) if m else "?"
    lines = [
        "date: " + datetime.datetime.now().isoformat(timespec="seconds"),
        "invargent: " + revision,
        "compiler_sha256: " + (file_sha256(compiler) if os.path.exists(compiler) else "missing"),
        "profile: " + (compiler_profile(compiler) if profile is None else profile),
        "ocaml: " + ocaml_version,
        "z3: " + first_line(["z3", "--version"]),
        "box: " + current_box(),
        "machine: %s, %s, %d cores" % (platform.platform(), cpu, os.cpu_count() or 0),
    ]
    if solvers is not None:
        for s in SOLVERS:
            if s in solvers:
                status = first_line(SOLVERS[s]["version"])
            elif shutil.which(SOLVERS[s]["exe"]):
                status = "not run"
            else:
                status = "not installed"
            lines.append("%s: %s" % (s, status))
    return lines


ANSWER_CHECK_FIELDS = ("answer_solves", "answer_solves_int",
                       "any_answer_solves", "any_answer_solves_int")
COLUMNS = ["program", "tier", "invargent", "infer_time", "checker_time", "obligations",
           "expected_type", "reference_target",
           "reference_sha256", "signature_sha256", "annotations", "predicates", "rules", "queries",
           "existential", "quantified", "answer_solves", "answer_solves_time",
           "answer_solves_int", "answer_solves_int_time",
           "dsolve_annotation_lines", "liquidhaskell_annotation_lines"]
AUTO_COLUMNS = ["auto_attempt", "auto_settings", "auto_failed_time"]
METRIC_COLUMNS = ["checker_verdict", "rejection_kind", "source_lines",
                  "existential_markers", "assertion_hints", "definitions",
                  "existential_signature"]


def write_export_only(results, tc, args):
    columns = ["program", "tier", "invargent", "checker_verdict", "infer_time",
               "horn_export", "predicates", "rules", "queries", "existential",
               "quantified", "flags", "fixture_sha256", "note", "detail",
               "budget_hints"]
    path = os.path.join(args.out, "export_only.csv")
    with open(path, "w", encoding="utf-8", newline="") as f:
        for line in tc + [limits_line(args, include_chc=False)]:
            f.write(f"# {line}\n")
        w = csv.DictWriter(f, fieldnames=columns, extrasaction="ignore")
        w.writeheader()
        w.writerows(results)
    print(f"Wrote {path}", file=sys.stderr)


def liquidhaskell_table():
    """The LiquidHaskell ports' annotation counts, keyed by example, as
    bench/liquid/check.py wrote them."""
    path = os.path.join(ROOT, "bench", "liquidhaskell.tsv")
    table = {}
    if os.path.exists(path):
        with open(path, encoding="utf-8") as f:
            for line in f:
                if line.startswith("#") or not line.strip():
                    continue
                f_cols = line.rstrip("\n").split("\t")
                table[f_cols[0]] = {"port": f_cols[1], "verdict": f_cols[2], "lines": f_cols[3],
                                    "checked": len(f_cols) > 4 and f_cols[4] == "yes"}
    return table


def dsolve_table():
    """DSolve's published results, keyed by the example that translates
    each benchmark."""
    table = {}
    with open(os.path.join(ROOT, "bench", "dsolve.tsv"), encoding="utf-8") as f:
        for line in f:
            if line.startswith("#") or not line.strip():
                continue
            f_cols = line.rstrip("\n").split("\t")
            table[f_cols[1]] = {"program": f_cols[0], "size_lines": f_cols[2], "dml_lines": f_cols[4],
                                "dsolve_lines": f_cols[6], "dsolve_chars": f_cols[7], "time": f_cols[8]}
    return table


def markdown_row(cells):
    return "| " + " | ".join(cells) + " |"


def markdown_cell(text):
    r"""Escape a Markdown table cell. Backslashes go first, so the
    backslash that escapes a pipe is not doubled.

    >>> print(markdown_cell(r"a \| b"))
    a \\\| b
    """
    return text.replace("\\", "\\\\").replace("|", "\\|")


def markdown(results, solvers, tc, args):
    integer_solvers = [s for s in solvers if SOLVERS[s]["int"]]
    out = ["# InvarGenT and CHC solvers on the benchmark set", ""]
    out += ["Generated by `bench/evaluate.py`. Toolchain and machine:", ""]
    out += ["- " + l for l in tc]
    out += ["- " + limits_line(args), ""]
    out += ["The CHC problem keeps the type shapes of InvarGenT's answer and asks for "
            "its numeric constraints. Each definition that no later definition uses "
            "starts from the precondition InvarGenT inferred for it (`-horn_entry "
            "inferred`). A solver's solution is checked by InvarGenT with a separate "
            "solver process. The default export keeps the declared index sorts. "
            + ("%s use%s the integer reading (`-horn_int`), which restricts "
               "rational indices to integers." % (", ".join(integer_solvers),
                                                  "s" if len(integer_solvers) == 1 else "")
               if integer_solvers else ""), ""]
    # Summary per tier.
    out += ["## Summary", ""]
    head = ["tier", "programs", "accepted", "expected type", "no annotations",
            "answer solves clauses"]
    for s in solvers:
        head += [s + " solved", s + " solution passes"]
    out += [markdown_row(head), "|" + "---|" * len(head)]
    for tier in ["dsolve", "gadt", "sprint", "all"]:
        rs = [r for r in results if tier == "all" or r["tier"] == tier]
        if not rs:
            continue
        acc = [r for r in rs if r.get("invargent") == "accepts"]
        cells = [tier, str(len(rs)), str(len(acc)),
                 str(sum(r.get("expected_type") == "yes" for r in acc)),
                 str(sum(r.get("annotations") == 0 for r in acc)),
                 "%d / %d" % (sum(r.get("answer_solves") == "passes" for r in acc),
                              sum(bool(r.get("answer_solves")) for r in acc))]
        for s in solvers:
            chc = [r for r in acc if r.get(s) not in (None, "not CHC", "no numeric constraint", "nothing to infer")]
            cells += ["%d / %d" % (sum(r.get(s) == "sat" for r in chc), len(chc)),
                      str(sum(r.get(s + "_model") == "passes" for r in chc))]
        out.append(markdown_row(cells))
    out += ["", "Solved counts are over the accepted programs whose clauses are "
            "ordinary CHC with at least one numeric constraint.", ""]
    # The DSolve benchmarks side by side.
    dsolve = dsolve_table()
    lh = liquidhaskell_table()
    out += ["## The DSolve benchmarks", "",
            "DSolve's columns are from Table 1 of the Liquid Types paper (PLDI 2008): "
            "the lines of manual annotation its DML version has, and the lines DSolve "
            "still needs (qualifiers beyond those it generates). Times are not comparable "
            "across machines. The LiquidHaskell column gives the smaller refinement line count "
            "from two ports of each example. In both ports, `bench/liquid/check.py` "
            "checks that deleting any one line makes the proof fail.", ""]
    head = ["program", "lines", "DML annotation", "DSolve annotation", "DSolve (s)",
            "LiquidHaskell annotation", "InvarGenT", "annotations", "InvarGenT (s)"]
    for s in solvers:
        head += [s, s + " (s)"]
    out += [markdown_row(head), "|" + "---|" * len(head)]
    by_name = {r["program"]: r for r in results}
    for example, d in dsolve.items():
        r = by_name.get(example, {})
        l = lh.get(example)
        cells = [example, d["size_lines"], d["dml_lines"], d["dsolve_lines"], d["time"],
                 (l["lines"] if l["verdict"] == "SAFE" and l["checked"] else "unchecked")
                 if l else "not ported",
                 r.get("invargent", "not run"), str(r.get("annotations", "")),
                 r.get("infer_time", "")]
        for s in solvers:
            cells += [r.get(s, ""), r.get(s + "_time", "")]
        out.append(markdown_row(cells))
    out.append("")
    # Full table.
    out += ["## Programs", ""]
    head = ["program", "tier", "InvarGenT", "checker verdict", "time (s)",
            "checker (s)", "obligations",
            "expected type", "annotations", "predicates", "existential heads",
            "answer solves clauses"]
    if integer_solvers:
        head += ["answer solves clauses (Int)"]
    for s in solvers:
        head += [s, s + " (s)", "solution"]
    head += ["note"]
    out += [markdown_row(head), "|" + "---|" * len(head)]
    for r in results:
        cells = [r["program"], r["tier"], r.get("invargent", ""),
                 r.get("checker_verdict", ""),
                 r.get("infer_time", ""), r.get("checker_time", ""),
                 r.get("obligations", ""), r.get("expected_type", ""),
                 str(r.get("annotations", "")), str(r.get("predicates", "")),
                 str(r.get("existential", "")), r.get("answer_solves", "")]
        if integer_solvers:
            cells += [r.get("answer_solves_int", "")]
        for s in solvers:
            cells += [r.get(s, ""), r.get(s + "_time", ""), r.get(s + "_model", "")]
        cells.append((r.get("note") or "") + ((" " + r["detail"]) if r.get("detail") else ""))
        out.append(markdown_row(markdown_cell(c) for c in cells))
    return "\n".join(out) + "\n"


def tally(rs, col):
    """Problems a solver found sat, found unsat, and left undecided."""
    sat = sum(r.get(col) == "sat" for r in rs)
    unsat = sum(r.get(col) == "unsat" for r in rs)
    return "%d / %d / %d" % (sat, unsat, len(rs) - sat - unsat)


def disagreements(rs, solvers):
    """Mismatches, definite verdicts without predictions, and failed checks."""
    found = []
    for r in rs:
        for s in solvers:
            exp, v = expected_for(r, s), r.get("any_" + s, "")
            suffix = reading_suffix(s)
            stops = r.get("any_answer_stops_at" + suffix, [])
            model = r.get("any_" + s + "_model", "")
            if r.get("any_answer_solves" + suffix) == "fails" and not only_entry_failures(stops):
                detail = "InvarGenT's answer check fails"
                if stops:
                    detail += " at " + "; ".join(stops)
                else:
                    detail += " without identifying an obligation"
                if v == "sat" and SOLVERS[s]["model"]:
                    detail += " (model check: %s)" % (model or "missing")
                found.append((r["program"], s, "no prediction", v, detail))
            elif not exp and v in ("sat", "unsat"):
                detail = "InvarGenT's answer supplies no prediction for this reading"
                if v == "sat" and SOLVERS[s]["model"]:
                    detail += " (model check: %s)" % (model or "missing")
                found.append((r["program"], s, "no prediction", v, detail))
            elif exp == "unsat" and v == "sat":
                found.append((r["program"], s, exp, v,
                              "the solution %s InvarGenT's check: %s"
                              % (model, r.get("root_preconditions") or "; ".join(stops))
                              if model == "passes" else
                              "the solution does not pass InvarGenT's check (%s)" % model))
            elif exp == "sat" and v == "unsat":
                found.append((r["program"], s, exp, v,
                              "InvarGenT's answer solves these clauses"))
            elif v == "sat" and SOLVERS[s]["model"] and model != "passes":
                found.append((r["program"], s, exp, v,
                              "the solution does not pass InvarGenT's check (%s)" % model))
    return found


def entry_any_clause_comparison(header):
    """Read the `clause_comparison` provenance marker from an entry_any header.

    Returns `'alpha-normalized'` or `'raw'` (the default for older CSVs that
    lack the marker), failing closed on unknown or duplicate values.
    """
    meta = parse_header_meta(header, keys=frozenset({"clause_comparison"}))
    mode = meta.get("clause_comparison", "raw")
    if mode not in ("alpha-normalized", "raw"):
        raise ValueError("unknown clause_comparison mode %r" % mode)
    return mode


def near_cap_answer_checks(rs, header):
    """Name answer checks at or above 95% of the recorded answer-check cap.

    Read the 'Horn answer and model checks N s per run' component of the
    limits metadata and the four answer-check time fields. Older tables
    can omit those fields.
    """
    if not any(r.get(field + "_time") for r in rs for field in ANSWER_CHECK_FIELDS):
        return []
    limits = parse_header_meta(header, keys={"limits"}).get("limits", "")
    cap_match = re.search(
        r"(?:^|, )Horn answer and model checks ([0-9]+(?:\.[0-9]{1,3})?) s per run(?:, |$)",
        limits,
    )
    if not cap_match:
        return []
    cap = cap_match.group(1)
    threshold = Decimal("0.95") * Decimal(cap)
    cells = []
    for r in rs:
        for field in ANSWER_CHECK_FIELDS:
            elapsed = r.get(field + "_time", "")
            if not elapsed:
                continue
            try:
                seconds = Decimal(elapsed)
            except InvalidOperation:
                raise ValueError(f"{r['program']}: invalid {field}_time {elapsed!r}") from None
            if not seconds.is_finite() or seconds < 0:
                raise ValueError(f"{r['program']}: invalid {field}_time {elapsed!r}")
            if seconds >= threshold:
                cells.append(f"- `{r['program']}` · `{field}` · {elapsed} s (cap {cap} s)")
    return cells


def entry_any_markdown(rs, solvers, tc, args=None):
    header = list(tc)
    if args is not None and not any(l.startswith("limits: ") for l in header):
        header.append(limits_line(args))
    alpha_compare = entry_any_clause_comparison(header) == "alpha-normalized"
    ints = [s for s in solvers if SOLVERS[s]["int"]]
    unsat_some = [r for r in rs if any(r.get("any_" + s) == "unsat" for s in solvers)]
    unsat_all = [r for r in unsat_some if all(r.get("any_" + s) == "unsat" for s in solvers)]
    needs = [r for r in rs if r.get("any_expected") == "unsat"]
    confirmed = 0
    for r in unsat_some:
        baseline = {reading_suffix(s) for s in solvers if r.get(s + "_model") == "passes"}
        baseline.update(suffix for suffix in ("", "_int")
                        if r.get("answer_solves" + suffix) == "passes")
        confirmed += any(r.get("any_" + s) == "unsat" and reading_suffix(s) in baseline
                         for s in solvers)
    out = ["# The CHC problems without the root preconditions", ""]
    out += ["Generated by `bench/evaluate.py --entry any`. Toolchain and machine:", ""]
    out += ["- " + l for l in header]
    out += [""]
    out += ["By default the export starts each root, a definition that no later "
            "definition uses, from the precondition InvarGenT inferred for it "
            "(`-horn_entry inferred`). With `-horn_entry any` the root starts from "
            "every input, so a solution has to make it safe everywhere. This run "
            "exports each problem both ways and gives both to the same solvers. The "
            "problems are those of the accepted programs whose clauses are ordinary "
            "CHC with at least one predicate.", ""]
    out += ["## Summary", ""]
    if unsat_some:
        out += ["**Of the %d problems, %d received an unsat verdict under "
                "`-horn_entry any`.** Every solver answered unsat on %d."
                % (len(rs), len(unsat_some), len(unsat_all)),
                "For %d of these problems, a checked solution satisfies the default "
                "clauses on a reading where a solver reported unsat under `any`."
                % confirmed]
    elif rs:
        out += ["None of the %d problems received an unsat verdict under "
                "`-horn_entry any`." % len(rs)]
    else:
        out += ["The selected programs yielded no ordinary CHC problems."]
    solved = [r for r in rs if any(r.get("any_" + s) == "sat"
                                  and r.get("any_" + s + "_model") == "passes"
                                  for s in solvers)]
    undecided = [(r["program"], s, expected_for(r, s), r.get("any_" + s, ""), r.get(s, ""))
                 for r in rs for s in solvers if r.get("any_" + s) not in ("sat", "unsat")]
    only_undecided = sum(all(r.get("any_" + s) not in ("sat", "unsat") for s in solvers)
                         for r in rs)
    if rs:
        out += ["%d have a solution from some solver that passes InvarGenT's "
                "check. Every solver left %d undecided." % (len(solved), only_undecided)]
    out.append("")
    agree = [r for r in rs if r.get("any_expected") == "sat"]
    silent = [r for r in rs if r.get("any_expected", "") not in ("sat", "unsat")]
    out += ["With the default index sorts, InvarGenT's answer solves the `any` clauses for %d "
            "problems. It solves the default clauses and reports failures only "
            "at entries under `any` for %d. If the inferred root preconditions "
            "are the weakest ones, those problems have no solution."
            % (len(agree), len(needs))
            + (" The answer gives no sat or unsat prediction for %s."
               % ", ".join("`%s`" % r["program"] for r in silent) if silent else ""), ""]
    out += ["An unsat verdict comes with no certificate that InvarGenT checks."
            + (" The integer reading restricts rational indices to integers. An unsat "
               "verdict on that reading also rules out a solution on the default "
               "export." if ints else ""), ""]
    diff_col = "entry clauses change" if alpha_compare else "export text differs"
    head = ["tier", "problems", diff_col, "answer stops at an entry",
            "unsat by some solver", "unsat by every solver"]
    for s in solvers:
        head += [s + ", inferred", s + ", any"]
    out += [markdown_row(head), "|" + "---|" * len(head)]
    uncompared = [r for r in rs if r.get("entries_differ") not in ("yes", "no")]
    for tier in ["dsolve", "gadt", "sprint", "all"]:
        ts = [r for r in rs if tier == "all" or r["tier"] == tier]
        if not ts:
            continue
        changed = sum(r.get("entries_differ") == "yes" for r in ts)
        uncompared_count = sum(tier == "all" or r["tier"] == tier for r in uncompared)
        comparison = str(changed)
        if uncompared_count:
            comparison += " (%d not compared)" % uncompared_count
        cells = [tier, str(len(ts)), comparison,
                 str(sum(r in needs for r in ts)),
                 str(sum(r in unsat_some for r in ts)),
                 str(sum(r in unsat_all for r in ts))]
        for s in solvers:
            cells += [tally(ts, s), tally(ts, "any_" + s)]
        out.append(markdown_row(cells))
    if alpha_compare:
        diff_caption = (
            "\"Entry clauses change\" counts the problems whose two exports "
            "differ up to bound-variable renaming, which happens when a root's "
            "inferred scheme has a numeric constraint. "
        )
    else:
        diff_caption = (
            "\"Export text differs\" counts the problems whose two exported "
            "clause files differ textually (including binder numbering, even "
            "when no root has a numeric precondition). "
        )
    if uncompared:
        diff_caption += 'Rows marked "not compared" have no recorded clause comparison. '
    out += ["", "A solver's cell counts sat / unsat / undecided, where undecided is "
            "unknown, a timeout or an error. " + diff_caption
            + "\"Answer stops at an entry\" counts those where InvarGenT's answer "
            "solves the default clauses and no longer solves the `any` clauses, "
            "using the default index sorts.", ""]
    if uncompared:
        out += ["## Uncompared exports", "", "| program | export note |", "|---|---|"]
        for r in uncompared:
            note = " ".join(r.get("any_export_note", "").splitlines())
            cells = [markdown_cell(c) for c in (r["program"], note)]
            out.append(markdown_row(cells))
        out.append("")
    out += ["## Cross-check against InvarGenT's answer", ""]
    found = disagreements(rs, solvers)
    if found:
        out += ["The table lists mismatches, definite verdicts without a prediction "
                "for the solver's reading, and failed answer or model checks. "
                "A problem expected unsat and found sat, with a solution that "
                "passes InvarGenT's check, has a root that is safe on more inputs "
                "than its inferred precondition admits. A problem expected sat and "
                "found unsat points at the export or at the solver.", ""]
        head = ["program", "solver", "expected", "verdict", "detail"]
        out += [markdown_row(head), "|" + "---|" * len(head)]
        for row in found:
            out.append(markdown_row(markdown_cell(c) for c in row))
    elif any(r.get("any_" + s) in ("sat", "unsat") for r in rs for s in solvers):
        out += ["Every definite verdict agrees with the prediction for its reading."]
    else:
        out += ["No definite verdicts to compare."]
    out.append("")
    if undecided:
        out += ["Undecided under `-horn_entry any`:", ""]
        head = ["program", "solver", "expected", "any", "inferred"]
        out += [markdown_row(head), "|" + "---|" * len(head)]
        out += [markdown_row(markdown_cell(c) for c in row)
                for row in undecided]
        out.append("")
    near_cap = near_cap_answer_checks(rs, header)
    if near_cap:
        out += ["## Answer checks near their wall-clock cap", ""] + near_cap + [""]
    out += ["## Programs", "",
            "\"Root preconditions\" shows the constraints of roots that have one "
            "signature each. \"Answer\" is InvarGenT's "
            "answer checked against the `any` clauses using the default index sorts"
            + (", and \"answer, Int\" against the integer reading" if ints else "")
            + ". Each solver has its verdict with inferred entries, then its verdict, "
            "time and checked solution under `any`.", ""]
    head = ["program", "tier", "root preconditions", "answer"] \
        + (["answer, Int"] if ints else [])
    for s in solvers:
        head += [s + ", inferred", s + ", any", "(s)", "solution"]
    out += [markdown_row(head), "|" + "---|" * len(head)]
    for r in rs:
        cells = [r["program"], r["tier"], r.get("root_preconditions", ""),
                 r.get("any_answer_solves", "")] \
            + ([r.get("any_answer_solves_int", "")] if ints else [])
        for s in solvers:
            cells += [r.get(s, ""), r.get("any_" + s, ""), r.get("any_" + s + "_time", ""),
                      r.get("any_" + s + "_model", "")]
        out.append(markdown_row(markdown_cell(c) for c in cells))
    return "\n".join(out) + "\n"


def split_legacy_stops(text):
    """Split a legacy semicolon-joined diagnostic string outside [...] brackets.

    >>> split_legacy_stops("the definition of node [limit; see -check_rlimit]; the definition of ray")
    ['the definition of node [limit; see -check_rlimit]', 'the definition of ray']
    >>> split_legacy_stops("")
    []
    """
    if not text:
        return []
    items, buf, depth = [], [], 0
    i = 0
    while i < len(text):
        ch = text[i]
        if ch == "[":
            depth += 1
            buf.append(ch)
            i += 1
        elif ch == "]" and depth > 0:
            depth -= 1
            buf.append(ch)
            i += 1
        elif depth == 0 and text.startswith("; ", i):
            items.append("".join(buf))
            buf = []
            i += 2
        else:
            buf.append(ch)
            i += 1
    if buf:
        items.append("".join(buf))
    return items


def decode_stops(row, field, has_json_col):
    """Decode per-reading diagnostic items from an entry_any.csv row."""
    raw_text = row.get(field) or ""
    if has_json_col:
        raw_json = row.get(field + "_json") or ""
        if not raw_json:
            if raw_text:
                raise ValueError("%s: %s is set without structured %s_json"
                                 % (row.get("program", "?"), field, field))
            return []
        try:
            items = json.loads(raw_json)
        except json.JSONDecodeError as e:
            raise ValueError("%s: invalid JSON in %s_json: %s"
                             % (row.get("program", "?"), field, e))
        if not isinstance(items, list) or not all(isinstance(x, str) for x in items):
            raise ValueError("%s: %s_json must be a JSON list of strings"
                             % (row.get("program", "?"), field))
        if raw_text and raw_text != "; ".join(items):
            raise ValueError("%s: %s disagrees with %s_json"
                             % (row.get("program", "?"), field, field))
        return items
    return split_legacy_stops(raw_text)


def write_entry_any(results, solvers, tc, args):
    """The comparison of the two entry modes: entry_any.csv and entry_any.md."""
    rs = [r for r in results if "any_export" in r]
    cols = ["program", "tier", "predicates", "rules", "queries", "roots",
            "root_preconditions", "entries_differ", "any_export", "answer_solves",
            "answer_solves_time", "answer_solves_int", "answer_solves_int_time",
            "any_answer_solves", "any_answer_solves_time", "any_answer_stops_at",
            "any_answer_stops_at_json", "any_expected", "any_answer_solves_int",
            "any_answer_solves_int_time",
            "any_answer_stops_at_int", "any_answer_stops_at_int_json",
            "any_expected_int"]
    for s in solvers:
        cols += [s, s + "_time", s + "_model"]
        cols += ["any_" + s + c for c in ("", "_time", "_model")]
    cols += ["any_export_note", "flags", "fixture_sha256"]
    header = list(tc)
    if args is not None and not any(l.startswith("limits: ") for l in header):
        header.append(limits_line(args))
    if not any(l.startswith("clause_comparison: ") for l in header):
        header.append("clause_comparison: alpha-normalized")
    with open(os.path.join(args.out, "entry_any.csv"), "w", encoding="utf-8", newline="") as f:
        for l in header:
            f.write("# " + l + "\n")
        w = csv.DictWriter(f, fieldnames=cols, extrasaction="ignore")
        w.writeheader()
        for r in rs:
            row = dict(r)
            for field in ("any_answer_stops_at", "any_answer_stops_at_int"):
                items = r.get(field, [])
                if isinstance(items, str):
                    items = [items] if items else []
                row[field] = "; ".join(items)
                row[field + "_json"] = json.dumps(items) if items else ""
            w.writerow(row)
    with open(os.path.join(args.out, "entry_any.md"), "w", encoding="utf-8") as f:
        f.write(entry_any_markdown(rs, solvers, header))
    print("Wrote %s/entry_any.{csv,md}" % args.out, file=sys.stderr)


def render_entry_any(out_dir):
    """Rebuild entry_any.md from entry_any.csv, preserving its recorded solver
    provenance and recomputing predictions from the structured diagnostics."""
    path = os.path.join(out_dir, "entry_any.csv")
    if not os.path.exists(path):
        sys.exit("%s: file not found" % path)
    header, fieldnames, records = read_csv_with_header(path)
    if not header:
        sys.exit("%s has no provenance header; cannot render report" % path)
    dups = duplicate_columns(fieldnames)
    if dups:
        sys.exit("%s has duplicate CSV columns: %s" % (path, ", ".join(dups)))
    partial = [s for s in SOLVERS if (s in fieldnames) != ("any_" + s in fieldnames)]
    if partial:
        sys.exit("%s has incomplete solver columns for %s"
                 % (path, ", ".join(partial)))
    solvers = [s for s in SOLVERS if s in fieldnames and "any_" + s in fieldnames]
    if not solvers:
        sys.exit("%s has no recognized solver columns" % path)
    required = ["program", "tier", "entries_differ", "answer_solves",
                "any_answer_solves", "any_answer_stops_at"]
    if any(SOLVERS[s]["int"] for s in solvers):
        required += ["answer_solves_int", "any_answer_solves_int",
                     "any_answer_stops_at_int"]
    missing = [c for c in required if c not in fieldnames]
    if missing:
        sys.exit("%s is missing required columns: %s" % (path, ", ".join(missing)))
    has_real_json = "any_answer_stops_at_json" in fieldnames
    has_int_json = "any_answer_stops_at_int_json" in fieldnames
    if has_real_json != has_int_json:
        sys.exit("%s has only one structured diagnostic JSON column; "
                 "both any_answer_stops_at_json and any_answer_stops_at_int_json "
                 "must be present (or neither, for a legacy CSV)" % path)
    has_json = has_real_json and has_int_json
    try:
        entry_any_clause_comparison(header)
        for r in records:
            if None in r or any(v is None for v in r.values()):
                raise ValueError("malformed CSV row for %r"
                                 % (r.get("program") or "?"))
            r["any_answer_stops_at"] = decode_stops(
                r, "any_answer_stops_at", has_json)
            r["any_answer_stops_at_int"] = decode_stops(
                r, "any_answer_stops_at_int", has_json)
            r["any_expected"] = expected(r, "")
            r["any_expected_int"] = expected(r, "_int")
        md = entry_any_markdown(records, solvers, header)
    except ValueError as e:
        sys.exit("Cannot render %s: %s" % (path, e))
    with open(os.path.join(out_dir, "entry_any.md"), "w", encoding="utf-8") as f:
        f.write(md)
    print("Wrote %s/entry_any.md" % out_dir, file=sys.stderr)


def compiler_path(path):
    """Validate the supplied path before realpath can collapse a missing directory and '..'."""
    if not os.path.isfile(path) or not os.access(path, os.X_OK):
        raise argparse.ArgumentTypeError(f"compiler is not an executable file: {path}")
    return os.path.realpath(path)


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("programs", nargs="*", help="only these programs")
    ap.add_argument("--tier", action="append", choices=sorted(KNOWN_TIERS),
                    help="only programs of this tier")
    ap.add_argument("--jobs", type=int, default=4,
                    help="programs evaluated in parallel (default 4); the checker's "
                    "time limits are wall-clock, so a loaded machine can turn a "
                    "verdict into 'undecided'")
    ap.add_argument("--infer-timeout", type=whole_time_limit, default=180,
                    help="seconds for the main InvarGenT run (default 180)")
    ap.add_argument("--answer-timeout", type=whole_time_limit, metavar="SECONDS",
                    help="seconds for one Horn answer or model check "
                    "(default: --infer-timeout plus 12 times --check-timeout in "
                    "seconds, using 60 s when --check-timeout is 0)")
    ap.add_argument("--chc-timeout", type=whole_time_limit, default=60,
                    help="seconds for one CHC solver run (default 60)")
    ap.add_argument("--solvers", default=",".join(SOLVERS),
                    help="comma-separated CHC solvers to run if installed "
                    "(default: all known). Only the default evaluation and "
                    "--entry any run CHC solvers. '' runs none in the default "
                    "evaluation; --entry any needs at least one installed "
                    "solver from the list. The other modes check the names "
                    "and run none")
    ap.add_argument("--entry", choices=["inferred", "any"], default="inferred",
                    help="'any' also exports each ordinary CHC problem with "
                    "-horn_entry any, runs the solvers on it, and writes "
                    "entry_any.csv and entry_any.md instead of the results files")
    ap.add_argument("--out", default=os.path.join(ROOT, "bench", "results"))
    ap.add_argument("--no-build", action="store_true",
                    help="run the release compiler already built, and record its "
                    "revision as not verified")
    ap.add_argument("--keep", action="store_true",
                    help="keep the work directory of each run and print its path")
    ap.add_argument("--export-only", action="store_true",
                    help="run the compiler and Horn export only and write export_only.csv")
    ap.add_argument("--round-trip", action="store_true",
                    help="infer each program's interface, verify the accepted "
                    "programs against it with -verify, and write round_trip.csv")
    ap.add_argument("--verify-timeout", type=whole_time_limit, default=VERIFY_TIMEOUT_S,
                    metavar="SECONDS",
                    help="with --round-trip, seconds for one -verify run "
                    "(default %d)" % VERIFY_TIMEOUT_S)
    ap.add_argument("--compiler", type=compiler_path,
                    help="with --export-only, --ablation-single-pass or "
                    "--reached-only, use this binary and skip the build")
    ap.add_argument("--check-timeout", type=int, metavar="MS",
                    help="value in ms passed to the compiler's -check_timeout "
                    "(default %d; 0 uses the resource limit alone)"
                    % DEFAULT_CHECK_TIMEOUT_MS)
    ap.add_argument("--ablation", action="store_true",
                    help="run InvarGenT alone with each proposal strategy off in turn, "
                    "and write ablation.{csv,md} instead of the solver table")
    ap.add_argument("--reached-only", action="store_true",
                    help="run InvarGenT alone once per program with %s "
                    "and write reached.csv without per-strategy ablation runs"
                    % " ".join(ABLATION_FLAGS))
    ap.add_argument("--ablation-full", action="store_true",
                    help="switch off each strategy in turn on every program, including "
                    "strategies the default run skipped. Can combine with "
                    "--ablation-single-pass")
    ap.add_argument("--ablation-single-pass", action="store_true",
                    help="run ablation once in parallel without serial retries on "
                    "differing cells, writing ablation_single_pass.csv with distinct "
                    "provenance (not accepted by --recheck or --ablation-render)")
    ap.add_argument("--recheck", action="store_true",
                    help="run each timed-out cell of the ablation.csv in --out again, "
                    "alone, and rewrite the table; a default run that now finishes "
                    "also gets first runs of its strategy cells")
    ap.add_argument("--ablation-render", action="store_true",
                    help="rewrite ablation.md from the ablation.csv in --out, "
                    "keeping the header of the run that wrote it")
    ap.add_argument("--entry-any-render", action="store_true",
                    help="rewrite entry_any.md from the entry_any.csv in --out, "
                    "keeping the recorded solver provenance and recomputing "
                    "predictions from the structured diagnostics")
    args = ap.parse_args()
    ablation_mode = (args.ablation or args.ablation_full
                     or args.ablation_single_pass
                     or args.recheck or args.ablation_render)
    if args.ablation_single_pass and (args.recheck or args.ablation_render):
        ap.error("--ablation-single-pass cannot be combined with --recheck or --ablation-render")
    if args.export_only and (ablation_mode or args.reached_only
                             or args.entry == "any" or args.entry_any_render):
        ap.error("--export-only cannot be combined with ablation, reached-only, or entry comparison")
    if args.reached_only and (ablation_mode or args.entry == "any" or args.entry_any_render):
        ap.error("--reached-only cannot be combined with ablation or entry comparison")
    if args.round_trip and (ablation_mode or args.reached_only or args.export_only
                            or args.entry == "any" or args.entry_any_render):
        ap.error("--round-trip cannot be combined with another mode")
    if args.verify_timeout != VERIFY_TIMEOUT_S and not args.round_trip:
        ap.error("--verify-timeout requires --round-trip")
    if args.compiler is not None and not (
            args.export_only or args.ablation_single_pass or args.reached_only):
        ap.error("--compiler requires --export-only, --ablation-single-pass or --reached-only")
    if args.check_timeout is not None:
        if ablation_mode or args.reached_only or args.entry_any_render:
            ap.error(
                "--check-timeout cannot be used with ablation, reached-only, or render modes"
            )
        if args.check_timeout < 0:
            ap.error("--check-timeout must be non-negative")
    if args.answer_timeout is not None:
        if (args.export_only or args.round_trip or ablation_mode or args.reached_only
                or args.entry_any_render):
            ap.error("--answer-timeout requires a default or --entry any evaluation")
    if args.entry == "any" and ablation_mode:
        ap.error("--entry any cannot be combined with an ablation mode")
    if args.entry_any_render and ablation_mode:
        ap.error("--entry-any-render cannot be combined with an ablation mode")
    try:
        requested_solvers = parse_solvers(args.solvers)
    except ValueError as e:
        ap.error(str(e))
    for flag, active in (
        ("--entry-any-render", args.entry_any_render),
        ("--recheck", args.recheck),
        ("--ablation-render", args.ablation_render),
    ):
        if active and (args.programs or args.tier):
            ap.error(
                "%s operates on the existing CSV in --out and cannot be "
                "combined with program or --tier selection" % flag
            )
    if args.entry_any_render:
        render_entry_any(args.out)
        return
    if args.recheck:
        recheck_timeouts(args)
        return
    if args.ablation_render:
        render_ablation(args.out, ablation_header(args.out))
        return
    if args.ablation_full or args.ablation_single_pass:
        args.ablation = True

    solvers = []
    if not (args.ablation or args.export_only or args.reached_only or args.round_trip):
        solvers = [s for s in requested_solvers if shutil.which(SOLVERS[s]["exe"])]
        if args.entry == "any" and not solvers:
            if requested_solvers:
                ap.error(
                    "--entry any requires at least one installed requested CHC solver "
                    "(none installed from: %s)" % ", ".join(requested_solvers)
                )
            ap.error("--entry any requires at least one installed requested CHC solver")
        if requested_solvers and not solvers:
            ap.error(
                "no requested CHC solver is installed: %s "
                "(pass --solvers '' to run without CHC solvers)"
                % ", ".join(requested_solvers)
            )

    all_rows = load_programs()
    if args.ablation or args.reached_only:
        all_rows = one_search(all_rows)
    try:
        rows = select_programs(all_rows, args.programs, args.tier)
    except ValueError as e:
        ap.error(str(e))

    if args.compiler is None:
        prepare_compiler(build=not args.no_build)
    if args.compiler:
        tc = toolchain(compiler=args.compiler, revision="unknown (supplied binary)",
                       ocaml_version="unknown (supplied binary)")
    elif args.ablation or args.reached_only:
        # The CHC solvers' versions do not matter here; z3 is still recorded in tc.
        if args.reached_only:
            out_files = ("reached.csv",)
        elif args.ablation_single_pass:
            out_files = ("ablation_single_pass.csv",)
        else:
            out_files = ("ablation.csv", "ablation.md")
        tc = toolchain(exclude_paths=output_artifact_paths(args.out, out_files),
                       built=not args.no_build)
    else:
        if args.export_only:
            out_files = ("export_only.csv",)
        elif args.round_trip:
            out_files = ("round_trip.csv",)
        elif args.entry == "any":
            out_files = ("entry_any.csv", "entry_any.md")
        else:
            out_files = ("results.csv", "results.md", "toolchain.txt")
        tc = toolchain(
            None if args.export_only or args.round_trip else solvers,
            exclude_paths=output_artifact_paths(args.out, out_files),
            built=not args.no_build,
        )
    print("\n".join(tc), file=sys.stderr)
    try:
        if args.reached_only:
            return reached_only(rows, args, tc)
        if args.ablation:
            return ablation(rows, args, tc)
    except ToolError as e:
        print(f"error: {e}", file=sys.stderr)
        return 1
    results = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        futures = [pool.submit(round_trip, row, args) if args.round_trip else
                   pool.submit(evaluate, row, args, solvers) for row in rows]
        for fut in concurrent.futures.as_completed(futures):
            r = fut.result()
            results.append(r)
            outcome = ("error" if "tool_error" in r else
                       r.get("round_trip") or r["invargent"])
            print("%-40s %-16s %s" % (r["program"], outcome,
                                      " ".join("%s=%s" % (s, r.get(s, "-")) for s in solvers)
                                      + ("  any: " + " ".join(r.get("any_" + s, "-") for s in solvers)
                                         if args.entry == "any" else "")),
                  file=sys.stderr)
    order = {row[0]: i for i, row in enumerate(rows)}
    results.sort(key=lambda r: order[r["program"]])
    errors = [r for r in results if "tool_error" in r]
    if errors:
        for r in errors:
            print(f"error: {r['program']}: {r['tool_error']}", file=sys.stderr)
        return 1
    os.makedirs(args.out, exist_ok=True)
    if args.export_only:
        write_export_only(results, tc, args)
        return
    if args.round_trip:
        write_round_trip(results, tc, args, len(all_rows))
        return
    dsolve = dsolve_table()
    lh = liquidhaskell_table()
    for r in results:
        if r["program"] in dsolve:
            r["dsolve_annotation_lines"] = dsolve[r["program"]]["dsolve_lines"]
        if r["program"] in lh and lh[r["program"]]["verdict"] == "SAFE" \
                and lh[r["program"]]["checked"]:
            r["liquidhaskell_annotation_lines"] = lh[r["program"]]["lines"]
    if args.entry == "any":
        write_entry_any(results, solvers, tc, args)
        return
    cols = COLUMNS + [c for s in solvers for c in (s, s + "_time", s + "_model")] \
        + ["flags"] + AUTO_COLUMNS \
        + ["fixture_sha256", "note", "detail", "budget_hints"] + METRIC_COLUMNS
    limits = limits_line(args)
    with open(os.path.join(args.out, "results.csv"), "w", encoding="utf-8", newline="") as f:
        for l in tc + [limits]:
            f.write("# " + l + "\n")
        w = csv.DictWriter(f, fieldnames=cols, extrasaction="ignore")
        w.writeheader()
        for r in results:
            w.writerow(r)
    with open(os.path.join(args.out, "results.md"), "w", encoding="utf-8") as f:
        f.write(markdown(results, solvers, tc, args))
    with open(os.path.join(args.out, "toolchain.txt"), "w", encoding="utf-8") as f:
        f.write("\n".join(tc + [limits]) + "\n")
    print("Wrote %s/results.{csv,md}" % args.out, file=sys.stderr)


if __name__ == "__main__":
    sys.exit(main())

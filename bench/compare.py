#!/usr/bin/env python3
"""Compare two benchmark CSVs by program and recorded variant or strategy.

Reads CSV cells and the leading invargent, compiler_sha256, profile, archive, limit,
limits, timeout_reruns, search, undecided, ablation_flags, ablation_mode and strategies metadata. Field
names must be unique and each row must have a unique key.
Only time, infer_time, checker_time, baseline_time and the known solver and answer-check
time columns are treated as timings. Other shared fields, including
signature_sha256, are compared as written, with whitespace normalization
for flags. The exact comparison includes obligations. A solver timeout can
trigger an invariant retry and change this count even when the verdict stays
the same.
Shared reference_target and reference_sha256 columns are compared
as recorded inputs.
`parity_tally.py` lists as `undecided` the pairs that still timed out after a
rerun. Where both tables list a program and a run in either row timed out, the
columns which that timeout left without an answer are set aside, and the pair
counts as undecided unless another column differs.
A change of build profile is reported once and is not a difference, because it
affects only timings. A table written before #1164 records no profile, and its
times count as not comparable with those of a recorded one.
Run metadata identifies the inputs, compares recorded run limits, search
mode and ablation mode once, and supplies ablation-wide flags (required when
either table has a strategy or reached column). When both tables record
different known search modes (`both`, `old`, `new`), comparison skips the
mode-dependent `outcome` column and the per-search columns of searches not
run by both tables, while still comparing fixture inputs, mode-independent
columns, and any common search's columns. When either side omits `# search:`
or records an unknown mode, all shared columns stay compared.
It cannot recover unrecorded effective options, fixture hashes or reference
provenance. The command reads no live fixtures, target files, logs or
rendered reports.

With --ablation (for CSVs carrying a strategy column):
- reports changes in the `# strategies:` header once (strategies added and
  removed) instead of repeating the full lists on every `all` row;
- compares `none`-row `detail` cells beginning with `"reached: "` as sets of
  comma-separated strategy names (printing strategies gained and lost),
  treating `"reached: unknown"` as unknown and any other or malformed
  `detail` text as raw strings;
- with --ignore-strategies, drops rows for the named strategies from both
  sides (reporting the count once), warns on any name absent from both tables'
  `# strategies:` headers, rows, and `none`-row `reached:` sets, and strips
  those names from both `# strategies:` sets and every `none`-row `reached:`
  list before comparing. The reserved row names `none` and `all` cannot be set
  aside.
Non-`none` `detail` text, live fixtures, `programs.tsv` and rendered reports
are deliberately outside this mode's parsing.

With --reached-sets, pair one reached-only CSV with one ablation CSV by
program, in either argument order. Read the reached-only `reached` column
and ablation `none` rows' `reached: ` detail cells as sets. This mode compares
only program membership and recorded reach. Each ablation program must have
a `none` row. Other row cells and run metadata
do not contribute to its verdict. An empty cell means an empty reached set,
`unknown` means no recorded set, and malformed reach cells are errors.

Outside --reached-sets, --fail-on-diff exits 1 when any non-timing field, recorded input
(including unavailable input warnings such as missing `flags`,
`fixture_sha256`, or `ablation_flags`), row membership, column schema, or
compared run metadata (`limit`, `limits`, `timeout_reruns`, `search`, `ablation_mode`, or
`--ablation` `strategies`) differs or cannot be verified, exits 3 when
undecided pairs are the only finding, and exits 0 only when
rows and recorded inputs agree or differ solely in timings. With
`--reached-sets --fail-on-diff`, a changed set or unpaired program exits 1.
Without `--fail-on-diff`, a completed comparison exits 0.
"""
import argparse
import csv
import json
import sys

import evaluate as ev
import parity_tally as pt


SOLVER_FIELDS = {prefix + solver
                 for prefix in ("", "any_") for solver in ev.SOLVERS}
SEARCH_SIDES = ("old", "new")
SEARCH_MODES = {
    "both": frozenset(SEARCH_SIDES),
    "old": frozenset({"old"}),
    "new": frozenset({"new"}),
}
SEARCH_COLUMNS = {
    side: frozenset(col for col in pt.CSV_COLUMNS + pt.PASS_COLUMNS + pt.REDUCER_COLUMNS
                    if col.startswith(side + "_"))
    for side in SEARCH_SIDES
}
PARITY_VERDICTS = {
    f"{side}_{field}"
    for side in SEARCH_SIDES
    for field in ("outcome", "checker_verdict", "rejection_kind")
}
TIMINGS = {"time", "infer_time", "checker_time", "baseline_time", "auto_failed_time"} | {
    solver + "_time" for solver in SOLVER_FIELDS
} | {
    field + "_time" for field in ev.ANSWER_CHECK_FIELDS
}
VERDICTS = {
    "invargent", "checker_verdict", "rejection_kind", "expected_type", "outcome", "baseline",
    "first_outcome", "verdict", "answer_solves", "answer_solves_int",
    "any_answer_solves", "any_answer_solves_int", "any_expected",
    "any_expected_int", "any_export", "horn_export", "round_trip",
} | SOLVER_FIELDS | {solver + "_model" for solver in SOLVER_FIELDS} | PARITY_VERDICTS
INPUTS = {"fixture_sha256", "flags"}
KEYS = {"program", "variant", "strategy"}
LIMITS = ("limit", "limits", "timeout_reruns")
EXIT_UNDECIDED = 3
METADATA = {
    "invargent", "compiler_sha256", "profile", "archive", "ablation_flags",
    "ablation_mode", "strategies", "search", "undecided", *LIMITS,
}


def row_label(key):
    program, variant = key
    return f"{program} [{variant}]" if variant else program


def read_run(path):
    header, fields, records = ev.read_csv_with_header(path, strict=True)
    if "program" not in fields or any(not field.strip() for field in fields):
        raise ValueError("expected named CSV columns including program")
    duplicates = ev.duplicate_columns(fields)
    if duplicates:
        raise ValueError("duplicate CSV columns: " + ", ".join(duplicates))
    if "variant" in fields and "strategy" in fields:
        raise ValueError("variant and strategy both present")

    rows = {}
    for row in records:
        if None in row or None in row.values() or not row["program"].strip():
            raise ValueError("malformed CSV row or empty program")
        key = row["program"], row.get("variant", row.get("strategy", ""))
        if key in rows:
            raise ValueError("duplicate row key: " + row_label(key))
        rows[key] = row

    meta = ev.parse_header_meta(header, METADATA)
    meta["undecided"] = frozenset(json.loads(meta.get("undecided", "[]")))
    return set(fields), rows, meta


def describe_run(label, path, meta):
    print(f"{label}: {path}")
    for field in ("invargent", "compiler_sha256", "profile", "archive"):
        if meta.get(field):
            print(f"  {field}: {meta[field]}")


RESERVED_ABLATION_ROWS = frozenset({"none", "all"})


def parse_ignored_strategies(values):
    """Parse --ignore-strategies arguments into a frozenset of strategy names."""
    ignored = set()
    for raw in values or ():
        if not raw:
            raise ValueError("empty --ignore-strategies value")
        for part in raw.split(","):
            if not part or part != part.strip() or any(ch.isspace() for ch in part):
                raise ValueError(f"malformed strategy name in --ignore-strategies: {raw!r}")
            if part in RESERVED_ABLATION_ROWS:
                raise ValueError(f"cannot set aside reserved ablation row {part!r}")
            ignored.add(part)
    return frozenset(ignored)


def parse_reached_detail(value):
    """Parse a `none`-row detail cell into ('set', list), ('unknown', None), or ('raw', value)."""
    prefix = "reached: "
    if not value.startswith(prefix):
        return "raw", value
    body = value[len(prefix):]
    if body == "unknown":
        return "unknown", None
    if body == "":
        return "set", []
    parts = body.split(",")
    if any(not p or p != p.strip() or any(ch.isspace() for ch in p) for p in parts):
        return "raw", value
    return "set", parts


def format_filtered_reached(kind, val, raw, ignored_strategies):
    if kind == "set" and ignored_strategies:
        kept = [s for s in val if s not in ignored_strategies]
        return "reached: " + ",".join(kept)
    return raw


def reached_delta(old, new):
    gained = sorted(new - old)
    lost = sorted(old - new)
    parts = []
    if gained:
        parts.append("gained " + ", ".join(gained))
    if lost:
        parts.append("lost " + ", ".join(lost))
    return "; ".join(parts)


def read_reached_sets(run):
    fields, rows, _ = run
    ablation = {"strategy", "detail"} <= fields and "reached" not in fields
    reached_only = "reached" in fields and not fields & {"strategy", "variant"}
    if not (ablation or reached_only):
        raise ValueError("expected reached-only CSV or ablation CSV with detail")
    sets = {}
    for (program, variant), row in rows.items():
        if ablation and variant != "none":
            continue
        detail = row["detail"] if ablation else "reached: " + row["reached"]
        kind, names = parse_reached_detail(detail)
        if kind == "raw" or (kind == "set" and "unknown" in names):
            raise ValueError(f"{program}: malformed reached set {detail!r}")
        sets[program] = None if kind == "unknown" else set(names)
    if ablation:
        missing = sorted({program for program, _ in rows} - sets.keys())
        if missing:
            raise ValueError("missing ablation none rows for " + ", ".join(missing))
    return ablation, sets


def format_reached_set(names):
    if names is None:
        return "unknown"
    return ", ".join(sorted(names)) if names else "empty set"


def show_reached_changes(before, after):
    changed = unpaired = 0
    for program in sorted(before.keys() | after.keys()):
        if program not in before or program not in after:
            side = "Baseline" if program in before else "Rerun"
            print(f"{side} only: {program}")
            unpaired += 1
            continue
        old, new = before[program], after[program]
        if old == new:
            continue
        delta = (reached_delta(old, new) if old is not None and new is not None
                 else f"{format_reached_set(old)} -> {format_reached_set(new)}")
        print(f"{program}: reached changed: {delta}")
        changed += 1
    print(f"Paired programs: {len(before.keys() & after.keys())}. "
          f"Unpaired programs: {unpaired}. Changed reached sets: {changed}.")
    return bool(changed or unpaired)


def show_changes(left, right, *, ablation=False, ignored_strategies=frozenset()):
    """Print the differences; return 0 for none, `EXIT_UNDECIDED` or 1."""
    left_fields, left_rows, left_meta = left
    right_fields, right_rows, right_meta = right
    old_flags = ev.normalize_flags(left_meta.get("ablation_flags", ""))
    new_flags = ev.normalize_flags(right_meta.get("ablation_flags", ""))
    ablation_flags_unknown = (
        (("strategy" in left_fields or "reached" in left_fields) and not old_flags)
        or (("strategy" in right_fields or "reached" in right_fields) and not new_flags)
    )
    old_strategies = set(ev.split_strategies(left_meta.get("strategies", "")))
    new_strategies = set(ev.split_strategies(right_meta.get("strategies", "")))
    if ablation and ignored_strategies:
        known_strategies = (
            old_strategies
            | new_strategies
            | {k[1] for k in left_rows}
            | {k[1] for k in right_rows}
        )
        for rows in (left_rows, right_rows):
            for (_, strat), row in rows.items():
                if strat == "none" and "detail" in row:
                    kind, val = parse_reached_detail(row["detail"])
                    if kind == "set":
                        known_strategies.update(val)
        unmatched = sorted(ignored_strategies - known_strategies)
        left_kept = {k: v for k, v in left_rows.items() if k[1] not in ignored_strategies}
        right_kept = {k: v for k, v in right_rows.items() if k[1] not in ignored_strategies}
        left_dropped = len(left_rows) - len(left_kept)
        right_dropped = len(right_rows) - len(right_kept)
        left_rows, right_rows = left_kept, right_kept
        print(
            f"Strategies set aside: {', '.join(sorted(ignored_strategies))} "
            f"(dropped {left_dropped + right_dropped} rows: "
            f"{left_dropped} baseline, {right_dropped} rerun)"
        )
        if unmatched:
            print(
                "Warning: set-aside strategies not present in either table: "
                + ", ".join(unmatched)
            )
    old_profile, new_profile = left_meta.get("profile"), right_meta.get("profile")
    if old_profile != new_profile:
        print(f"Build profile changed: {old_profile!r} -> {new_profile!r}. "
              "The times are not comparable.")
    limits_changed = False
    for field in LIMITS:
        old, new = left_meta.get(field), right_meta.get(field)
        if old != new:
            limits_changed = True
            print(f"Run limits changed: {field} ({old!r} -> {new!r})")
    old_search, new_search = left_meta.get("search"), right_meta.get("search")
    search_changed = old_search != new_search
    skipped_search_fields = set()
    if search_changed:
        if old_search in SEARCH_MODES and new_search in SEARCH_MODES:
            common_searches = sorted(SEARCH_MODES[old_search] & SEARCH_MODES[new_search])
            skipped_search_fields.add("outcome")
            for side, cols in SEARCH_COLUMNS.items():
                if side not in common_searches:
                    skipped_search_fields.update(cols)
            if common_searches:
                scope_note = f" (comparing common search: {', '.join(common_searches)})"
            else:
                scope_note = " (no common search; comparing inputs and mode-independent fields)"
            print(f"Search mode changed: {old_search!r} -> {new_search!r}{scope_note}")
        else:
            print(f"Search mode changed: {old_search!r} -> {new_search!r}")
    old_ablation_mode = left_meta.get("ablation_mode")
    new_ablation_mode = right_meta.get("ablation_mode")
    ablation_mode_changed = old_ablation_mode != new_ablation_mode
    if ablation_mode_changed:
        print(f"Ablation mode changed: {old_ablation_mode!r} -> {new_ablation_mode!r}")
    strategies_changed = False
    if ablation:
        if not old_strategies or not new_strategies:
            strategies_changed = True
            old_state = "present" if old_strategies else "missing"
            new_state = "present" if new_strategies else "missing"
            print(f"Strategies metadata unknown (baseline: {old_state}, rerun: {new_state})")
        else:
            old_eff = old_strategies - ignored_strategies
            new_eff = new_strategies - ignored_strategies
            added = sorted(new_eff - old_eff)
            removed = sorted(old_eff - new_eff)
            if added or removed:
                strategies_changed = True
                parts = []
                if added:
                    parts.append("added " + ", ".join(added))
                if removed:
                    parts.append("removed " + ", ".join(removed))
                print("Strategies changed: " + "; ".join(parts))
    for label, fields in (("Baseline-only", left_fields - right_fields),
                          ("Rerun-only", right_fields - left_fields)):
        if fields:
            print(f"{label} columns: {', '.join(sorted(fields))}")

    common_fields = left_fields & right_fields
    inputs = INPUTS | ({"reference_target", "reference_sha256"} & common_fields)
    shared = sorted(common_fields - KEYS - inputs - skipped_search_fields)
    listed_undecided = left_meta["undecided"] & right_meta["undecided"]
    paired = changed = timing = unpaired = undecided = 0
    for key in sorted(left_rows.keys() | right_rows.keys()):
        before, after = left_rows.get(key), right_rows.get(key)
        label = row_label(key)
        if before is None or after is None:
            side = "Baseline" if after is None else "Rerun"
            print(f"{side} only: {label}")
            unpaired += 1
            continue
        paired += 1
        problems = []
        unanswered = (pt.timeout_columns(before) | pt.timeout_columns(after)
                      if key[0] in listed_undecided else frozenset())
        for field in sorted(inputs - unanswered):
            old, new = before.get(field), after.get(field)
            if field == "flags" and old is not None and new is not None:
                old, new = ev.normalize_flags(old), ev.normalize_flags(new)
            if old is None or new is None or (field == "fixture_sha256" and not (old and new)):
                problems.append(f"input unknown: {field} ({old!r} -> {new!r})")
            elif old != new:
                problems.append(f"input changed: {field} ({old!r} -> {new!r})")
        if old_flags != new_flags:
            problems.append(f"input changed: ablation_flags ({old_flags!r} -> {new_flags!r})")
        if ablation_flags_unknown:
            problems.append("input unknown: ablation_flags")
        if not ablation and (before.get("strategy") == "all" or after.get("strategy") == "all"):
            if not old_strategies or not new_strategies:
                problems.append("input unknown: strategies disabled by all")
            elif old_strategies != new_strategies:
                problems.append(f"input changed: strategies disabled by all "
                                f"({sorted(old_strategies)} -> {sorted(new_strategies)})")

        timing_changed = False
        for field in shared:
            if field in unanswered:
                continue
            old, new = before[field], after[field]
            if old == new:
                continue
            if field in TIMINGS:
                timing_changed = True
                continue
            if ablation and field == "detail" and key[1] == "none":
                old_kind, old_val = parse_reached_detail(old)
                new_kind, new_val = parse_reached_detail(new)
                if old_kind == "set" and new_kind == "set":
                    old_eff = set(old_val) - ignored_strategies
                    new_eff = set(new_val) - ignored_strategies
                    delta = reached_delta(old_eff, new_eff)
                    if delta:
                        problems.append("reached changed: " + delta)
                    continue
                old = format_filtered_reached(old_kind, old_val, old, ignored_strategies)
                new = format_filtered_reached(new_kind, new_val, new, ignored_strategies)
            kind = "verdict" if field in VERDICTS else "field"
            problems.append(f"{kind} changed: {field} ({old!r} -> {new!r})")
        timing += timing_changed
        if problems:
            changed += 1
            source = before.get("verdict_source")
            suffix = f" (baseline verdict source: {source})" if source else ""
            print(f"{label}{suffix}")
            for problem in problems:
                print("  " + problem)
        elif unanswered:
            undecided += 1
            print(f"{label}: undecided, a run timed out "
                  f"({before['outcome']!r} -> {after['outcome']!r})")

    print(f"Paired rows: {paired}. Unpaired rows: {unpaired}.")
    print(f"Pairs with input warnings or non-timing differences: {changed}. "
          f"Pairs with timing differences: {timing}.")
    if undecided:
        print(f"Undecided pairs: {undecided}.")
    clean = (
        not limits_changed
        and not search_changed
        and not ablation_mode_changed
        and not strategies_changed
        and changed == unpaired == 0
        and left_fields == right_fields
    )
    if not clean:
        return 1
    if undecided:
        return EXIT_UNDECIDED
    print("Only timings changed." if timing else "No row differences.")
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    modes = ap.add_mutually_exclusive_group()
    modes.add_argument("--ablation", action="store_true",
                       help="strategy-aware diff for ablation.csv tables")
    modes.add_argument("--reached-sets", action="store_true",
                       help="compare reached-only and ablation default-run reach by program")
    ap.add_argument("--ignore-strategies", action="append", default=[],
                    metavar="NAMES",
                    help="comma-separated strategies to set aside (requires --ablation)")
    ap.add_argument("--fail-on-diff", action="store_true",
                    help="exit 1 when any non-timing field, recorded or unavailable "
                         "input, row set, schema, or compared metadata differs, and 3 "
                         "when undecided pairs are the only finding")
    ap.add_argument("baseline")
    ap.add_argument("rerun")
    args = ap.parse_args(argv)
    if args.ignore_strategies and not args.ablation:
        ap.error("--ignore-strategies requires --ablation")
    try:
        ignored = parse_ignored_strategies(args.ignore_strategies)
    except ValueError as e:
        ap.error(str(e))
    runs, reached = [], []
    for path in (args.baseline, args.rerun):
        try:
            run = read_run(path)
            runs.append(run)
            if args.reached_sets:
                reached.append(read_reached_sets(run))
        except (OSError, ValueError, csv.Error) as e:
            ap.error(f"{path}: {e}")
    if args.ablation and any("strategy" not in run[0] for run in runs):
        ap.error("--ablation requires CSVs with a strategy column")
    if args.reached_sets and reached[0][0] == reached[1][0]:
        ap.error("--reached-sets requires one reached-only CSV and one ablation CSV")
    describe_run("Baseline", args.baseline, runs[0][2])
    describe_run("Rerun", args.rerun, runs[1][2])
    if args.reached_sets:
        status = int(show_reached_changes(reached[0][1], reached[1][1]))
    else:
        status = show_changes(*runs, ablation=args.ablation, ignored_strategies=ignored)
    return status if args.fail_on_diff else 0


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""Compare two benchmark CSVs by program and recorded variant or strategy.

Reads CSV cells and the leading invargent, compiler_sha256, archive, limit,
limits, ablation_flags and strategies metadata. Field names must be unique
and each row must have a unique key.
Only time, infer_time, baseline_time and the known solver time columns
are treated as timings. Other shared fields are compared as written,
with whitespace normalization for flags. Run metadata identifies the
inputs and supplies ablation-wide flags. It cannot recover unrecorded
effective options or fixture hashes, and the command reads no live
fixtures, logs or rendered reports.
"""
import argparse
import csv

import evaluate as ev


SOLVER_FIELDS = {prefix + solver
                 for prefix in ("", "any_") for solver in ev.SOLVERS}
TIMINGS = {"time", "infer_time", "baseline_time"} | {
    solver + "_time" for solver in SOLVER_FIELDS
}
VERDICTS = {
    "invargent", "checker_verdict", "rejection_kind", "outcome", "baseline",
    "first_outcome", "answer_solves", "answer_solves_int", "any_answer_solves",
    "any_answer_solves_int", "any_expected", "any_expected_int", "any_export",
    "horn_export",
} | SOLVER_FIELDS | {solver + "_model" for solver in SOLVER_FIELDS}
INPUTS = {"fixture_sha256", "flags"}
KEYS = {"program", "variant", "strategy"}
LIMITS = ("limit", "limits")
METADATA = {"invargent", "compiler_sha256", "archive", "ablation_flags", "strategies", *LIMITS}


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

    return set(fields), rows, ev.parse_header_meta(header, METADATA)


def describe_run(label, path, meta):
    print(f"{label}: {path}")
    for field in ("invargent", "compiler_sha256", "archive"):
        if meta.get(field):
            print(f"  {field}: {meta[field]}")


def show_changes(left, right):
    left_fields, left_rows, left_meta = left
    right_fields, right_rows, right_meta = right
    shared = sorted((left_fields & right_fields) - KEYS - INPUTS)
    old_flags = ev.normalize_flags(left_meta.get("ablation_flags", ""))
    new_flags = ev.normalize_flags(right_meta.get("ablation_flags", ""))
    ablation_flags_unknown = (("strategy" in left_fields and not old_flags)
                              or ("strategy" in right_fields and not new_flags))
    old_strategies = set(ev.split_strategies(left_meta.get("strategies", "")))
    new_strategies = set(ev.split_strategies(right_meta.get("strategies", "")))
    limits_changed = False
    for field in LIMITS:
        old, new = left_meta.get(field), right_meta.get(field)
        if old != new:
            limits_changed = True
            print(f"Run limits changed: {field} ({old!r} -> {new!r})")
    for label, fields in (("Baseline-only", left_fields - right_fields),
                          ("Rerun-only", right_fields - left_fields)):
        if fields:
            print(f"{label} columns: {', '.join(sorted(fields))}")

    paired = changed = timing = unpaired = 0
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
        for field in sorted(INPUTS):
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
        if before.get("strategy") == "all" or after.get("strategy") == "all":
            if not old_strategies or not new_strategies:
                problems.append("input unknown: strategies disabled by all")
            elif old_strategies != new_strategies:
                problems.append(f"input changed: strategies disabled by all "
                                f"({sorted(old_strategies)} -> {sorted(new_strategies)})")

        timing_changed = False
        for field in shared:
            old, new = before[field], after[field]
            if old == new:
                continue
            if field in TIMINGS:
                timing_changed = True
                continue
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

    print(f"Paired rows: {paired}. Unpaired rows: {unpaired}.")
    print(f"Pairs with input warnings or non-timing differences: {changed}. "
          f"Pairs with timing differences: {timing}.")
    if not limits_changed and changed == unpaired == 0 and left_fields == right_fields:
        print("Only timings changed." if timing else "No row differences.")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("baseline")
    ap.add_argument("rerun")
    args = ap.parse_args()
    runs = []
    for path in (args.baseline, args.rerun):
        try:
            runs.append(read_run(path))
        except (OSError, ValueError, csv.Error) as e:
            ap.error(f"{path}: {e}")
    describe_run("Baseline", args.baseline, runs[0][2])
    describe_run("Rerun", args.rerun, runs[1][2])
    show_changes(*runs)


if __name__ == "__main__":
    main()

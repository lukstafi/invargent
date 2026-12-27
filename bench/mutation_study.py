#!/usr/bin/env python3
"""Plan and run single edits of the paper's accepted benchmarks.

Read only the trusted manifest, the settings that replace -auto in it
(bench/auto_settings.tsv), its .gadt sources, the paper's results.csv
and the committed plan. Regeneration supplies its own results and plan
from the same run. --retry-exports reads the plan digest, row keys and
compile status in the primary run. Diagnostics are opaque. GuardProbe locates source tokens in parsed definitions
and constructor declarations. It excludes test clauses, static assertion
predicates, schemes, primitives, strings, comments and implicit guard terms.
Only literal, guard, premise and index ranges below are eligible.

--report reads only the archived evaluation results.csv and the mutation
directory's plan.csv, results.csv and annotated.csv (strict UTF-8 CSVs with
leading `#` provenance headers on the three result files and none on
plan.csv). It checks clean `invargent` and `compiler_sha256` provenance,
closed tier (`evaluate.KNOWN_TIERS`) and evaluation-outcome allowlists,
exact cohort agreement between evaluation and plan (program set, acceptance
partition, `fixture_sha256` and flag tokens), exact `plan_sha256` and
matching `compiler_sha256` across primary and replay runs, the `# retry:`
marker on annotated.csv only, candidate-to-sample counts, exact row-key
coverage, and valid stage transitions. Every accepted mutant must run or
fail to link in its last table, as the paper's generator requires. A retry
that never ran therefore stops the report. Neither tool counts the retry of
an original, so that one may end in any valid outcome. The report does not read bench/programs.tsv,
live `.gadt` fixtures, `detail` diagnostics or Git history, and writes no
files; Markdown tables go to stdout only after all checks pass.

Each job creates its own empty temporary directory. Its input and all compiler
outputs start absent, with fixed filenames. No existing file, link, FIFO,
device, descriptor path or other destination is accepted from the caller.
CSV goes to stdout. Discard a partial output and rerun from the plan.
Only a zero exit after all jobs gives a complete table.

Read checker verdicts and the -time summary using evaluate.py. An assertion
is the OCaml 5.5.1 runtime's uncaught Assert_failure on stderr. Other
abnormal exits remain visible for inspection. Do not classify their cause
or infer the truth of a test from its Boolean type.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import csv
from hashlib import sha256
import io
import json
from pathlib import Path
import re
import sys
import tempfile

import evaluate as ev


PROBE = Path(ev.ROOT) / "_build/default/src/GuardProbe.exe"
RESULTS = Path(ev.ROOT) / "bench/results"
PLAN = RESULTS / "mutation/plan.csv"
FAMILIES = ("guard", "literal", "constructor")
TIER_LABELS = (("dsolve", "DSolve"), ("gadt", "GADT"), ("sprint", "Sprint"))
FAMILY_LABELS = (("guard", "Guard"), ("literal", "Literal"), ("constructor", "Constructor"))
EDIT_KINDS = frozenset({"guard", "literal", "premise", "index"})
EVAL_FIELDS = ("program", "tier", "invargent", "flags", "fixture_sha256")
EVAL_OUTCOMES = frozenset({"accepts", "rejects", "checker rejects", "timeout", "killed"})
REJECT_VERDICTS = frozenset({
    "search_failure", "value_restriction", "refuted", "undecided", "timeout",
})
RUNTIME_OUTCOMES = frozenset({"ok", "assertion", "other", "signal", "timeout"})
RETRY_MARKER = "-full_annot on compile failures"
PLAN_FIELDS = ("program", "edit", "start", "end", "replacement", "tests",
               "guards", "literals", "constructors", "flags", "fixture_sha256")
RESULT_FIELDS = ("program", "edit", "start", "end", "verdict", "compile",
                 "link", "runtime", "detail")


def edit_family(kind):
    return "constructor" if kind in ("premise", "index") else kind


def replacement(kind, original):
    if kind == "guard" and original in ("<=", "≤"):
        return " + 1 " + original
    if kind == "premise":
        return "0 = 0"
    if kind in ("literal", "index") and re.fullmatch(r"-?[0-9]+", original):
        n = int(original)
        return str(n - 1 if n == (1 << 62) - 1 else n + 1)
    raise ValueError(f"unexpected {kind} site: {original!r}")


def sample(name, raw, sites):
    def rank(edit):
        key = json.dumps(["mutation-v1", name, *edit], separators=(",", ":"))
        return sha256(key.encode()).digest(), edit

    candidates = {family: set() for family in FAMILIES}
    for start, end, kind in sites:
        if not 0 <= start < end <= len(raw):
            raise ValueError(f"{name}: invalid {kind} range")
        old = raw[start:end].decode()
        new = replacement(kind, old)
        family = edit_family(kind)
        if new != old:
            candidates[family].add((kind, start, end, new))
    counts = [len(group) for group in candidates.values()]
    edits = [edit for group in candidates.values() for edit in sorted(group, key=rank)[:2]]
    return counts, edits


def probe(name, raw, flags):
    status, output, err, _ = ev.run_split(
        [PROBE, "mutations", name, *flags], 30, stdin=raw.decode())
    result = json.loads(output) if status == 0 else None
    if not isinstance(result, list):
        raise ValueError(f"{name}: probe failed: {err}")
    return result


def make_plan(results=RESULTS / "results.csv"):
    _, _, published = ev.read_csv_with_header(results, strict=True)
    by_name = {r["program"]: r["invargent"] for r in published}
    # Later manifest additions fall outside the published cohort.
    programs = [row for row in ev.one_search(ev.load_programs()) if row[0] in by_name]
    if (len(by_name) != len(published) or
            sorted(by_name) != sorted(row[0] for row in programs)):
        raise ValueError("each paper program must occur once in the manifest and the table")
    buf = io.StringIO()
    writer = csv.writer(buf, lineterminator="\n")
    writer.writerow(PLAN_FIELDS)
    for name, _, flags, _, _ in programs:
        raw, digest = ev.read_fixture(name)
        if set(flags.split()) & {"-no_check", "-no_ml", "-no_sig"}:
            raise ValueError(f"{name}: incompatible flags")
        if by_name[name] != "accepts":
            writer.writerow([name, "excluded", "", "", "", "", "", "", "", flags, digest])
            continue
        tests, sites = probe(name, raw, flags.split())
        counts, edits = sample(name, raw, sites)
        writer.writerow([name, "original", "", "", "", tests, *counts, flags, digest])
        for kind, start, end, new in edits:
            # An invalid edit invalidates the plan. Never draw a substitute.
            probe(name, raw[:start] + new.encode() + raw[end:], flags.split())
            writer.writerow([name, kind, start, end, new, "", "", "", "", "", ""])
    return buf.getvalue()


def jobs(plan):
    for row in csv.DictReader(io.StringIO(plan)):
        name = row["program"]
        if row["edit"] in ("original", "excluded"):
            raw, digest = ev.read_fixture(name)
            if digest != row["fixture_sha256"]:
                raise ValueError(f"{name}: fixture changed")
            flags = row["flags"].split()
            source = raw
        else:
            a, b = int(row["start"]), int(row["end"])
            source = raw[:a] + row["replacement"].encode() + raw[b:]
        yield row, source, flags


def run_export(work):
    for step, cmd in enumerate((["ocamlc", "-w", "-25", "-c", "case.ml"],
                                ["ocamlc", "-o", "case.exe", "case.cmo"],
                                ["./case.exe"])):
        status, out, err, _ = ev.run_split(cmd, 30, cwd=work)
        if status == 0:
            continue
        detail = ev.join_output(out, err).strip()
        outcome = "timeout" if status is None else "failed"
        if step == 2 and status is not None:
            if re.search(r'^Fatal error: exception Assert_failure\(".*", \d+, \d+\)$',
                         err, re.M):
                outcome = "assertion"
            elif status < 0:
                outcome = "signal"
            else:
                outcome = "other"
        return ["ok"] * step + [outcome] + [""] * (2 - step) + [detail[-400:]]
    return ["ok", "ok", "ok", ""]


def run_job(job):
    row, source, flags = job
    key = [row[k] for k in RESULT_FIELDS[:4]]
    with tempfile.TemporaryDirectory(prefix="invargent-mutation-") as temp:
        work = Path(temp)
        (work / "case.gadt").write_bytes(source)
        cmd = ["timeout", "-k", "5", "600", "timeout", "-k", "5", "180",
               ev.EXE, "-time", "-no_verif",
               "-keep_assert_false", *flags, *ev.checker_timeout_flags(None), "case.gadt"]
        status, out, _ = ev.run(cmd, 610, cwd=work)
        checked = any(ev.CHECKER_TIMING.fullmatch(line) for line in out.splitlines())
        original = row["edit"] in ("original", "excluded")
        if status in (124, 137) and not checked:
            return key + ["timeout", "", "", "", ""]
        if status != 0:
            headline, verdict = ev.checker_failure(out)
            if (checked or status != 2 or (headline and not verdict) or "Fatal error:" in out
                    or "Internal error while inferring" in out):
                detail = f"compiler error ({status}): {out[-500:]}"
                if checked or original:
                    raise ValueError(f"{key}: {detail}")
                return key + ["tool_error", "", "", "", detail]
            return key + [verdict or ev.classify_rejection(out), "", "", "",
                          headline or ev.rejection_detail(out)]
        if not checked:
            raise ValueError(f"{key}: no checker summary")
        if not all((work / f"case.{ext}").is_file() for ext in ("gadti", "ml")):
            raise ValueError(f"{key}: missing export")
        if row["edit"] == "excluded":
            raise ValueError(f"{key}: new acceptance, extend the cohort before running")
        return key + ["accepted", *run_export(work)]


def _row_key(row):
    return tuple(row[k] for k in RESULT_FIELDS[:4])


def retry_exports(all_jobs, digest, primary=PLAN.with_name("results.csv")):
    header, _, rows = ev.read_csv_with_header(primary, strict=True)
    if ev.parse_header_meta(header, keys={"plan_sha256"}).get("plan_sha256") != digest:
        raise ValueError("primary run used a different plan")
    by_key = {_row_key(row): row for row in rows}
    if len(by_key) != len(rows) or by_key.keys() != {_row_key(job[0]) for job in all_jobs}:
        raise ValueError("primary run does not cover the plan exactly once")
    return [(row, src, [*flags, "-full_annot"]) for row, src, flags in all_jobs
            if by_key[_row_key(row)]["compile"] == "failed"]


def run_study(plan, retry=False, plan_path=PLAN):
    if plan.encode() != plan_path.read_bytes():
        raise ValueError("saved plan differs from regenerated sample")
    digest = sha256(plan.encode()).hexdigest()
    all_jobs = list(jobs(plan))
    if retry:
        all_jobs = retry_exports(all_jobs, digest, plan_path.with_name("results.csv"))
        print("# retry:", RETRY_MARKER)
    for line in ev.toolchain():
        print("#", line)
    print("# plan_sha256:", digest)
    print("# limits: inference 180 s, checker 60000 ms, compile/link/run 30 s each")
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(RESULT_FIELDS)
    pool = ThreadPoolExecutor(max_workers=2)
    try:
        for original in (True, False):
            group = (job for job in all_jobs
                     if (job[0]["edit"] in ("original", "excluded")) == original)
            pending = [pool.submit(run_job, job) for job in group]
            # Surface exceptions immediately, even behind a slow earlier
            # case. Keep the table in plan order within each phase.
            for done in as_completed(pending):
                done.result()
            writer.writerows(job.result() for job in pending)
            sys.stdout.flush()
    finally:
        pool.shutdown(cancel_futures=True)


def _is_hex(value, length):
    return bool(re.fullmatch(f"[0-9a-f]{{{length}}}", value or ""))


def _is_uint(value):
    return bool(re.fullmatch(r"0|[1-9][0-9]*", value or ""))


def _read_plan(plan_path):
    raw = plan_path.read_bytes()
    digest = sha256(raw).hexdigest()
    reader = csv.DictReader(io.StringIO(raw.decode("utf-8"), newline=""), strict=True)
    if reader.fieldnames != list(PLAN_FIELDS):
        raise ValueError(f"plan.csv: expected columns {list(PLAN_FIELDS)}, got {reader.fieldnames}")
    planned = {}
    baselines = {}
    originals = {}
    edits = []
    for row in reader:
        if None in row or any(v is None for v in row.values()):
            raise ValueError("plan.csv: malformed row width")
        program = row["program"]
        edit = row["edit"]
        if not program:
            raise ValueError("plan.csv: empty program name")
        key = _row_key(row)
        if key in planned:
            raise ValueError(f"plan.csv: duplicate row {key}")
        planned[key] = row
        if edit in ("original", "excluded"):
            if program in baselines:
                raise ValueError(f"plan.csv: duplicate baseline row for {program}")
            if row["start"] or row["end"] or row["replacement"]:
                raise ValueError(f"plan.csv: unexpected edit range on {edit} row for {program}")
            if not _is_hex(row["fixture_sha256"], 64):
                raise ValueError(f"plan.csv: invalid fixture_sha256 for {program}")
            baselines[program] = row
            if edit == "original":
                if not all(_is_uint(row[f]) for f in ("tests", "guards", "literals", "constructors")):
                    raise ValueError(f"plan.csv: invalid counts for {program}")
                originals[program] = row
            elif any(row[f] for f in ("tests", "guards", "literals", "constructors")):
                raise ValueError(f"plan.csv: unexpected counts on excluded row for {program}")
        elif edit in EDIT_KINDS:
            if not (_is_uint(row["start"]) and _is_uint(row["end"])
                    and int(row["start"]) < int(row["end"])):
                raise ValueError(f"plan.csv: invalid byte range for {key}")
            if not row["replacement"]:
                raise ValueError(f"plan.csv: empty replacement for {key}")
            if any(row[f] for f in ("tests", "guards", "literals", "constructors",
                                    "flags", "fixture_sha256")):
                raise ValueError(f"plan.csv: unexpected baseline fields on edit {key}")
            edits.append(key)
        else:
            raise ValueError(f"plan.csv: unknown edit kind {edit!r} for {program}")
    if not baselines:
        raise ValueError("plan.csv: empty table")
    sampled = {(program, family): 0 for program in originals for family in FAMILIES}
    for key in edits:
        if key[0] not in originals:
            raise ValueError(f"plan.csv: edit for non-original program {key[0]}")
        sampled[key[0], edit_family(key[1])] += 1
    for program, orig in originals.items():
        for family in FAMILIES:
            expected = min(2, int(orig[family + "s"]))
            got = sampled[program, family]
            if got != expected:
                raise ValueError(
                    f"plan.csv: {program} {family} sample count {got} != min(2, {orig[family + 's']})")
    return digest, planned, baselines, originals, edits


def _require_provenance(label, meta):
    for key, length in (("invargent", 40), ("compiler_sha256", 64)):
        if not _is_hex(meta.get(key), length):
            raise ValueError(
                f"{label}: missing or non-clean provenance: {key} is {meta.get(key)!r}")


def _read_evaluation(eval_path):
    header, fields, rows = ev.read_csv_with_header(eval_path, strict=True)
    meta = ev.parse_header_meta(header, {"invargent", "compiler_sha256"})
    _require_provenance("evaluation results.csv", meta)
    if not fields or len(set(fields)) != len(fields):
        raise ValueError("evaluation results.csv: missing or duplicate columns")
    missing = [f for f in EVAL_FIELDS if f not in fields]
    if missing:
        raise ValueError(f"evaluation results.csv: missing required columns {missing}")
    by_program = {}
    for row in rows:
        if None in row or any(v is None for v in row.values()):
            raise ValueError("evaluation results.csv: malformed row width")
        program = row["program"]
        if not program or program in by_program:
            raise ValueError(f"evaluation results.csv: missing or duplicate program {program!r}")
        if row["tier"] not in ev.KNOWN_TIERS:
            raise ValueError(f"evaluation results.csv: unknown tier {row['tier']!r} for {program}")
        if row["invargent"] not in EVAL_OUTCOMES:
            raise ValueError(
                f"evaluation results.csv: unknown outcome {row['invargent']!r} for {program}")
        if not _is_hex(row["fixture_sha256"], 64):
            raise ValueError(f"evaluation results.csv: invalid fixture_sha256 for {program}")
        by_program[program] = row
    if not by_program:
        raise ValueError("evaluation results.csv: empty table")
    return by_program


def _read_mutation_results(path, expected_keys, plan_digest, *, is_retry):
    label = path.name
    header, fields, rows = ev.read_csv_with_header(path, strict=True)
    if fields != list(RESULT_FIELDS):
        raise ValueError(f"{label}: expected columns {list(RESULT_FIELDS)}, got {fields}")
    meta = ev.parse_header_meta(header, {"invargent", "plan_sha256", "compiler_sha256", "retry"})
    if meta.get("plan_sha256") != plan_digest:
        raise ValueError(f"{label}: plan_sha256 does not match plan.csv")
    _require_provenance(label, meta)
    if is_retry:
        if meta.get("retry") != RETRY_MARKER:
            raise ValueError(f"{label}: missing or unexpected retry marker")
    elif "retry" in meta:
        raise ValueError(f"{label}: unexpected retry marker in primary results")
    data = {}
    for row in rows:
        if None in row or any(v is None for v in row.values()):
            raise ValueError(f"{label}: malformed row width")
        key = _row_key(row)
        if key in data:
            raise ValueError(f"{label}: duplicate row {key}")
        v, c, link, run = (row[f] for f in ("verdict", "compile", "link", "runtime"))
        if key[1] == "excluded" and v == "accepted":
            raise ValueError(f"{label}: excluded program accepted for {key}")
        if v == "accepted":
            valid = (
                (c == "ok" and link == "ok" and run in RUNTIME_OUTCOMES)
                or (c == "ok" and link in {"failed", "timeout"} and not run)
                or (c in {"failed", "timeout"} and not link and not run)
            )
        else:
            valid = (
                (v in REJECT_VERDICTS
                 or (v == "tool_error" and key[1] in EDIT_KINDS)
                 or (v == "parse_error" and key[1] == "excluded"))
                and not (c or link or run)
            )
        if not valid:
            raise ValueError(f"{label}: inconsistent stages for {key}")
        data[key] = row
    if data.keys() != expected_keys:
        missing = len(expected_keys - data.keys())
        extra = len(data.keys() - expected_keys)
        raise ValueError(
            f"{label}: row keys do not match expected set (missing {missing}, extra {extra})")
    return meta, data


def report(evaluation=RESULTS / "results.csv", mutation_dir=PLAN.parent):
    eval_path = Path(evaluation)
    mut_dir = Path(mutation_dir)
    if not mut_dir.is_dir():
        raise ValueError(f"mutation directory not found: {mut_dir}")
    plan_digest, planned, baselines, originals, edits = _read_plan(mut_dir / "plan.csv")
    eval_by_program = _read_evaluation(eval_path)
    if eval_by_program.keys() != baselines.keys():
        only_eval = sorted(eval_by_program.keys() - baselines.keys())
        only_plan = sorted(baselines.keys() - eval_by_program.keys())
        parts = []
        if only_eval:
            parts.append(f"only in evaluation ({len(only_eval)}): {', '.join(only_eval[:5])}")
        if only_plan:
            parts.append(f"only in plan ({len(only_plan)}): {', '.join(only_plan[:5])}")
        raise ValueError("cohort mismatch between evaluation and plan: " + "; ".join(parts))
    for program in sorted(baselines):
        plan_row = baselines[program]
        eval_row = eval_by_program[program]
        if (plan_row["edit"] == "original") != (eval_row["invargent"] == "accepts"):
            raise ValueError(
                f"cohort mismatch for {program}: plan has {plan_row['edit']!r}, "
                f"evaluation has {eval_row['invargent']!r}")
        if plan_row["fixture_sha256"] != eval_row["fixture_sha256"]:
            raise ValueError(
                f"cohort mismatch for {program}: fixture_sha256 differs "
                f"(plan {plan_row['fixture_sha256'][:8]}, evaluation {eval_row['fixture_sha256'][:8]})")
        # The plan holds one search per program, so an -auto row is compared
        # through the settings that won in the evaluation.
        if plan_row["flags"].split() != ev.winning_flags(eval_row):
            raise ValueError(
                f"cohort mismatch for {program}: flags differ "
                f"(plan {plan_row['flags']!r}, evaluation {eval_row['flags']!r})")
    primary_meta, primary = _read_mutation_results(
        mut_dir / "results.csv", planned.keys(), plan_digest, is_retry=False)
    retry_keys = {k for k, r in primary.items() if r["compile"] == "failed"}
    retry_meta, retry = _read_mutation_results(
        mut_dir / "annotated.csv", retry_keys, plan_digest, is_retry=True)
    if retry_meta["compiler_sha256"] != primary_meta["compiler_sha256"]:
        raise ValueError("mutation cohort mismatch: compiler_sha256 changed between primary and retry")

    effective = {**primary, **retry}
    # Keep this rule equal to mutation_counts in doc/icfp27/gen_numbers.py.
    # A looser one passes a study that the paper then refuses.
    unaccounted = sorted(k for k in edits if primary[k]["verdict"] == "accepted"
                         and not effective[k]["runtime"] and effective[k]["link"] != "failed")
    if unaccounted:
        raise ValueError(f"unaccounted accepted mutant {unaccounted[0]}")
    edits_by_program = {program: 0 for program in originals}
    for key in edits:
        edits_by_program[key[0]] += 1

    lines = [
        "| Tier | Originals | No eligible edit | Mutants | Accepted | Failed to link |",
        "|---|---:|---:|---:|---:|---:|",
    ]
    totals = [0, 0, 0, 0, 0]
    for tier, label in TIER_LABELS:
        tier_originals = [p for p in originals if eval_by_program[p]["tier"] == tier]
        tier_edits = [k for k in edits if eval_by_program[k[0]]["tier"] == tier]
        counts = [
            len(tier_originals),
            sum(edits_by_program[p] == 0 for p in tier_originals),
            len(tier_edits),
            sum(primary[k]["verdict"] == "accepted" for k in tier_edits),
            sum(primary[k]["verdict"] == "accepted" and effective[k]["link"] == "failed"
                for k in tier_edits),
        ]
        totals = [a + b for a, b in zip(totals, counts)]
        lines.append(f"| {label} | {' | '.join(str(c) for c in counts)} |")
    lines.append(f"| Total | {' | '.join(str(c) for c in totals)} |")
    lines.append("")
    lines.extend([
        "| Edit family | Eligible originals | Mutants | Accepted | Failed to link |",
        "|---|---:|---:|---:|---:|",
    ])
    for family, label in FAMILY_LABELS:
        fam_edits = [k for k in edits if edit_family(k[1]) == family]
        counts = [
            len({k[0] for k in fam_edits}),
            len(fam_edits),
            sum(primary[k]["verdict"] == "accepted" for k in fam_edits),
            sum(primary[k]["verdict"] == "accepted" and effective[k]["link"] == "failed"
                for k in fam_edits),
        ]
        lines.append(f"| {label} | {' | '.join(str(c) for c in counts)} |")
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--plan", action="store_true")
    mode.add_argument("--run", action="store_true")
    mode.add_argument("--retry-exports", action="store_true")
    mode.add_argument("--report", action="store_true")
    parser.add_argument("--evaluation", type=Path,
                        help="archived evaluation results.csv for --report")
    parser.add_argument("--mutation-dir", type=Path,
                        help="directory holding plan.csv, results.csv and annotated.csv for --report")
    args = parser.parse_args()
    if not args.report and (args.evaluation is not None or args.mutation_dir is not None):
        parser.error("--evaluation and --mutation-dir require --report")
    if args.report:
        evaluation = RESULTS / "results.csv" if args.evaluation is None else args.evaluation
        mutation_dir = PLAN.parent if args.mutation_dir is None else args.mutation_dir
        try:
            sys.stdout.write(report(evaluation, mutation_dir))
        except (ValueError, OSError, csv.Error, UnicodeDecodeError) as exc:
            sys.exit(f"mutation_study.py: {exc}")
        return
    ev.dune_build("src/GuardProbe.exe", check=True)
    plan = make_plan()
    if args.plan:
        sys.stdout.write(plan)
    else:
        ev.prepare_compiler()
        run_study(plan, args.retry_exports)


if __name__ == "__main__":
    main()

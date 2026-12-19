#!/usr/bin/env python3
"""Plan and run single edits of the paper's accepted benchmarks.

Read only the trusted manifest, its .gadt sources, the paper's results.csv
and the committed plan. Regeneration supplies its own results and plan
from the same run. --retry-exports reads the plan digest, row keys and
compile status in the primary run. Diagnostics are opaque. GuardProbe locates source tokens in parsed definitions
and constructor declarations. It excludes test clauses, static assertion
predicates, schemes, primitives, strings, comments and implicit guard terms.
Only literal, guard, premise and index ranges below are eligible.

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
PLAN_FIELDS = ("program", "edit", "start", "end", "replacement", "tests",
               "guards", "literals", "constructors", "flags", "fixture_sha256")
RESULT_FIELDS = ("program", "edit", "start", "end", "verdict", "compile",
                 "link", "runtime", "detail")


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
        family = "constructor" if kind in ("premise", "index") else kind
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
    programs = [row for row in ev.load_programs() if row[0] in by_name]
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


def retry_exports(all_jobs, digest, primary=PLAN.with_name("results.csv")):
    header, _, rows = ev.read_csv_with_header(primary, strict=True)
    if ev.parse_header_meta(header, keys={"plan_sha256"}).get("plan_sha256") != digest:
        raise ValueError("primary run used a different plan")

    def key(row):
        return tuple(row[k] for k in RESULT_FIELDS[:4])

    by_key = {key(row): row for row in rows}
    if len(by_key) != len(rows) or by_key.keys() != {key(job[0]) for job in all_jobs}:
        raise ValueError("primary run does not cover the plan exactly once")
    return [(row, src, [*flags, "-full_annot"]) for row, src, flags in all_jobs
            if by_key[key(row)]["compile"] == "failed"]


def run_study(plan, retry=False, plan_path=PLAN):
    if plan.encode() != plan_path.read_bytes():
        raise ValueError("saved plan differs from regenerated sample")
    digest = sha256(plan.encode()).hexdigest()
    all_jobs = list(jobs(plan))
    if retry:
        all_jobs = retry_exports(all_jobs, digest, plan_path.with_name("results.csv"))
        print("# retry: -full_annot on compile failures")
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--plan", action="store_true")
    mode.add_argument("--run", action="store_true")
    mode.add_argument("--retry-exports", action="store_true")
    args = parser.parse_args()
    plan = make_plan()
    if args.plan:
        sys.stdout.write(plan)
    else:
        run_study(plan, args.retry_exports)


if __name__ == "__main__":
    main()

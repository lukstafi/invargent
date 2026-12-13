#!/usr/bin/env python3
"""Replace one numeric source guard at a time in accepted programs.tsv rows.

GuardProbe reads the parser's if/eif and when guards (one site per entire
conjunction, including in tests), never Boolean conditions or text in strings
and comments. Only a located single-comparison replacement in the compiler's
own hole report goes back through inference and Checker.check_program. No
scheme is inserted and no inferred signature or runtime behaviour is compared.
For an unavailable hole report, the JSON goal field supplies an opaque
explanation. The driver groups equal strings without interpreting their prose.
"""

import argparse
import collections
import concurrent.futures
import json
from pathlib import Path
import subprocess
import sys

import evaluate as ev


PROBE = Path(ev.ROOT) / "_build/default/src/GuardProbe.exe"


def probe(mode, row, source):
    name, _, flags, _, _ = row
    cmd = [str(PROBE), mode, name, *flags.split(),
           "-check_timeout", str(ev.DEFAULT_CHECK_TIMEOUT_MS)]
    try:
        run = subprocess.run(cmd, input=source, capture_output=True, timeout=600,
                             check=True)
    except subprocess.TimeoutExpired:
        return "timeout"
    except subprocess.CalledProcessError as exc:
        raise RuntimeError(f"{mode} {name}: {exc}: {exc.stderr!r}") from exc
    return json.loads(run.stdout)


def evaluate_site(row, source, site):
    start, end, kind = site
    if not 0 <= start < end <= len(source):
        raise ValueError(f"{row[0]}: invalid guard range {site}")
    # Either delimiter may touch a parenthesised operand in the source.
    masked = source[:start] + b" ? " + source[end:]
    report = probe("report", row, masked)
    if report == "timeout":
        return report, None, None
    if not isinstance(report, dict):
        raise ValueError(f"{row[0]}: expected a hole report at {site}, got {report!r}")
    hole, = report["holes"]
    span = (start + 1, start + 2)

    def offsets(obj):
        return obj["start"]["offset"], obj["end"]["offset"]

    if offsets(hole) != span:
        raise ValueError(f"{row[0]}: report misses the mask at {site}")
    status = hole["status"]
    if status == "unavailable":
        reason = hole["goal"]
        if not isinstance(reason, str) or not reason:
            raise ValueError(f"{row[0]}: missing unavailable explanation at {site}")
        return status, None, reason
    if status != "goal":
        return status, None, None
    guard = hole["guard"]
    if guard["kind"] != kind:
        raise ValueError(f"{row[0]}: wrong guard kind at {site}")
    edit = guard["replacement"]
    if edit is None:
        if guard["else_status"] == "undecided":
            return "undecided", None, None
        if guard["else_status"] == "fails":
            return "else_failed", None, None
        outcome = "index_only" if guard["status"] == "ok" else guard["status"]
        return outcome, None, None
    if (guard["status"] != "ok" or len(guard["condition"]) != 1
            or offsets(edit) != span or not edit["text"]
            or guard["else_status"] != (None if kind == "when" else "checks")):
        raise ValueError(f"{row[0]}: unexpected replacement at {site}: {guard}")
    a, b = offsets(edit)
    edited = masked[:a] + edit["text"].encode() + masked[b:]
    return probe("check", row, edited), edit["text"], None


def evaluate_fixture(row):
    source = (Path(ev.EXAMPLES) / (row[0] + ".gadt")).read_bytes()
    sites = probe("baseline", row, source)
    if isinstance(sites, str):
        return sites, []
    return "accepted", [(site, *evaluate_site(row, source, site)) for site in sites]


def run(rows, jobs):
    if len({row[0] for row in rows}) != len(rows):
        raise ValueError("duplicate program name")
    baselines = collections.Counter()
    outcomes = collections.Counter()
    unavailable_reasons = collections.Counter()
    offered = 0
    print("program\tstart\tend\tkind\toutcome\tedit\tunavailable_reason")
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        for row, (baseline, results) in zip(rows, pool.map(evaluate_fixture, rows)):
            baselines[baseline] += 1
            print(row[0], "", "", "baseline", baseline, "", "", sep="\t")
            for site, outcome, edit, reason in results:
                outcomes[outcome] += 1
                offered += edit is not None
                if reason is not None:
                    unavailable_reasons[reason] += 1
                print(row[0], *site, outcome, edit or "",
                      json.dumps(reason) if reason is not None else "", sep="\t")
            sys.stdout.flush()
    print("# baselines", json.dumps(baselines, sort_keys=True))
    print("# sites", json.dumps(outcomes, sort_keys=True))
    print("# unavailable reasons", json.dumps(unavailable_reasons, sort_keys=True))
    print(f"# eligible={sum(outcomes.values())} offered={offered} "
          f"accepted={outcomes['accepted']} index_only={outcomes['index_only']} "
          f"undecided={outcomes['undecided'] + outcomes['timeout']}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("programs", nargs="*")
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    selection = ev.select_programs(ev.load_programs(), args.programs)
    subprocess.run(["dune", "build", "src/GuardProbe.exe"], cwd=ev.ROOT, check=True)
    run(selection, args.jobs)

#!/usr/bin/env python3
"""Replace one numeric source guard at a time in accepted programs.tsv rows.

GuardProbe reads the parser's if/eif and when guards (one site per entire
conjunction, including in tests), never Boolean conditions or text in strings
and comments. Only a located single-comparison replacement in the compiler's
own hole report goes back through inference and Checker.check_program. No
scheme is inserted and no inferred signature or runtime behaviour is compared.
For an unavailable hole report, the JSON goal field supplies an opaque
explanation. The driver groups equal strings without interpreting their prose.

--compare reads the seven-column TSV emitted below. Before the exact header it
skips non-TSV preamble lines. After the header it reads rows, blank lines and
trailing footers marked by #, EXECUTION SLOT, EXECUTION HOLD, EXECUTION LEG
or exit=N. A recorded nonzero exit invalidates the report. With --strict,
each report must include the driver's newline-terminated # eligible summary
in its footer. This checks the line's format only. It neither recounts the
rows nor checks which fixtures ran. The comparison pairs baseline verdicts,
edit strings and site outcomes by byte range. Unavailable explanations and
footer totals do not affect agreement. It opens no fixtures and runs no
compiler. Exit 1 means a difference, and exit 2 means invalid input.
"""

import argparse
import collections
import concurrent.futures
import json
from pathlib import Path
import re
import subprocess
import sys

import evaluate as ev


PROBE = Path(ev.ROOT) / "_build/default/src/GuardProbe.exe"
REPORT_HEADER = "program\tstart\tend\tkind\toutcome\tedit\tunavailable_reason"
SITE_KINDS = {"if", "eif", "when"}
FOOTER_PREFIXES = ("#", "EXECUTION SLOT ", "EXECUTION HOLD ", "EXECUTION LEG ")
REPORT_SUMMARY = re.compile(
    r"# eligible=[0-9]+ offered=[0-9]+ accepted=[0-9]+ index_only=[0-9]+ undecided=[0-9]+\n"
)


def read_report(path, *, strict=False):
    rows = {}
    header = footer = complete = False
    with open(path, encoding="utf-8") as report:
        for lineno, raw in enumerate(report, 1):
            line = raw.rstrip("\n")
            where = f"{path}:{lineno}"
            if not header:
                if line == REPORT_HEADER:
                    header = True
                elif "\t" in line:
                    raise ValueError(f"{where}: expected seven-column guard report header")
                continue
            if not line:
                continue
            status = re.fullmatch(r"exit=([0-9]+)", line)
            if status is not None and int(status[1]) != 0:
                raise ValueError(f"{where}: failed guard report ({line})")
            if status is not None or ("\t" not in line and line.startswith(FOOTER_PREFIXES)):
                footer = True
                if strict and REPORT_SUMMARY.fullmatch(raw):
                    complete = True
                continue
            if footer:
                raise ValueError(f"{where}: unexpected content after guard report footer")
            fields = line.split("\t")
            if len(fields) != 7:
                raise ValueError(f"{where}: expected 7 columns, got {len(fields)}")
            program, start, end, kind, outcome, edit, reason = fields
            if not program.strip() or not outcome.strip():
                raise ValueError(f"{where}: empty program or outcome")
            if kind == "baseline":
                if start or end or edit or reason:
                    raise ValueError(f"{where}: baseline must have empty offsets, edit and reason")
                key = program, None, None
            else:
                if kind not in SITE_KINDS:
                    raise ValueError(f"{where}: unknown guard kind {kind!r}")
                if not (re.fullmatch(r"[0-9]+", start) and re.fullmatch(r"[0-9]+", end)
                        and int(start) < int(end)):
                    raise ValueError(f"{where}: invalid guard byte range ({start!r}, {end!r})")
                key = program, int(start), int(end)
            if key in rows:
                raise ValueError(f"{where}: duplicate key for {site_label(key)}")
            rows[key] = kind, outcome, edit
    if not header:
        raise ValueError(f"{path}: missing guard report header")
    if not rows:
        raise ValueError(f"{path}: guard report has no rows")
    if strict and not complete:
        raise ValueError(f"{path}: missing complete # eligible summary line")
    return rows


def site_label(key):
    program, start, end = key
    return f"{program} baseline" if start is None else f"{program} [{start},{end})"


def compare_reports(base, head):
    keys = sorted(base.keys() | head.keys(),
                  key=lambda key: (key[0], -1 if key[1] is None else key[1], key[2]))
    for key in keys:
        if key in base and key in head and base[key][0] != head[key][0]:
            raise ValueError(f"kind mismatch for {site_label(key)} "
                             f"({base[key][0]!r} -> {head[key][0]!r})")

    changed = False
    for key in keys:
        label = site_label(key)
        if key not in head or key not in base:
            side = "Base" if key in base else "Head"
            print(f"{side} only: {label}")
            changed = True
            continue
        kind, old_outcome, old_edit = base[key]
        _, new_outcome, new_edit = head[key]
        if old_outcome != new_outcome:
            field = "baseline verdict" if kind == "baseline" else "outcome"
            print(f"{label}: {field} changed ({old_outcome!r} -> {new_outcome!r})")
            changed = True
        if old_edit != new_edit:
            print(f"{label}: edit changed ({old_edit!r} -> {new_edit!r})")
            changed = True
    if not changed:
        print("No baseline, edit or outcome differences.")
    return changed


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
    print(REPORT_HEADER)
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


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("programs", nargs="*")
    parser.add_argument("--jobs", type=int, help="parallel probes (default: 2)")
    parser.add_argument("--compare", nargs=2, metavar=("BASE", "HEAD"),
                        help="compare two saved guard-hole TSV reports")
    parser.add_argument("--strict", action="store_true",
                        help="require the final summary in both --compare reports")
    args = parser.parse_args(argv)
    if args.strict and not args.compare:
        parser.error("--strict requires --compare")
    if args.compare:
        if args.programs or args.jobs is not None:
            parser.error("--compare takes only two saved reports")
        try:
            base, head = (read_report(path, strict=args.strict) for path in args.compare)
            return int(compare_reports(base, head))
        except (OSError, ValueError) as e:
            parser.error(str(e))
    selection = ev.select_programs(ev.load_programs(), args.programs)
    subprocess.run(["dune", "build", "src/GuardProbe.exe"], cwd=ev.ROOT, check=True)
    run(selection, 2 if args.jobs is None else args.jobs)
    return 0


if __name__ == "__main__":
    sys.exit(main())

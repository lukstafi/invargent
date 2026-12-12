#!/usr/bin/env python3
"""Generate numbers.tex and tables.tex for the paper from the benchmark table.

Every number the paper cites about the evaluation is a macro defined here, so
that rerunning bench/evaluate.py and then this script refreshes the paper.

    python3 doc/icfp27/gen_numbers.py           # from the repository root
    dune build @paper                        # the same, then the PDF

Inputs: bench/results/results.csv, bench/results/toolchain.txt,
bench/dsolve.tsv and bench/liquidhaskell.tsv. --results-dir reads the
first two from another directory. A count with missing measurements stays
open until the table is rerun.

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
"""
import argparse
import csv
import itertools
import os
import re
import statistics
import sys

TIERS = ["dsolve", "gadt", "sprint"]
TIER_NAMES = {"dsolve": "DSolve", "gadt": "GADT", "sprint": "Sprint", "all": "All"}
SOLVERS = ["spacer", "spacer_int", "eldarica"]
SOLVER_NAMES = {"spacer": "Spacer", "spacer_int": "Spacer (Int)",
                "eldarica": "Eldarica", "golem": "Golem"}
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


def programs_with(values):
    return sum(v > 0 for v in values)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default=os.path.join(os.path.dirname(__file__), "..", ".."))
    ap.add_argument("--out", default=os.path.dirname(__file__) or ".")
    ap.add_argument(
        "--results-dir",
        help="read results.csv and toolchain.txt from this directory instead "
        "of <root>/bench/results, so another box's output can be checked "
        "against the committed numbers.tex and tables.tex; the generated "
        "files still name bench/results/results.csv as their source")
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

    with open(os.path.join(results_dir, "results.csv"), encoding="utf-8", newline="") as f:
        lines = iter(f)
        first = next((line for line in lines if not line.startswith("#")), None)
        if first is not None:
            reader = csv.DictReader(itertools.chain([first], lines))
            fieldnames = list(reader.fieldnames or [])
            rows = list(reader)
        else:
            fieldnames, rows = [], []
    seen_fields = set()
    dup_fields = []
    for col in fieldnames:
        if col in seen_fields and col not in dup_fields:
            dup_fields.append(col)
        seen_fields.add(col)
    if dup_fields:
        sys.exit("gen_numbers.py: results.csv has duplicate CSV columns: %s"
                 % ", ".join(dup_fields))
    by_name = {r["program"]: r for r in rows}
    # bench/evaluate.py writes a solver's columns only when the solver is
    # installed. A table without one of them is not the table of the paper.
    missing = [s for s in SOLVERS if s not in fieldnames]
    if missing:
        sys.exit("gen_numbers.py: results.csv has no column for %s: rerun "
                 "bench/evaluate.py with every solver installed (bench/setup.sh)"
                 % ", ".join(missing))
    if "rejection_kind" not in fieldnames:
        sys.exit("gen_numbers.py: results.csv has no 'rejection_kind' column: "
                 "rerun bench/evaluate.py to regenerate it")
    try:
        for r in rows:
            outcome = r.get("invargent")
            if outcome not in TABLE_VERDICTS:
                raise ValueError(
                    "%s: unsupported invargent outcome %r (expected one of %s)"
                    % (r.get("program", "?"), outcome,
                       ", ".join(sorted(TABLE_VERDICTS)))
                )
            rejection_kind(r)
            if outcome == "accepts" and r.get("expected_type") not in REFERENCE_VERDICTS:
                raise ValueError(
                    "%s: invalid expected_type %r for accepted row (expected one of %s)"
                    % (r.get("program", "?"), r.get("expected_type"),
                       ", ".join(sorted(REFERENCE_VERDICTS)))
                )
    except ValueError as e:
        sys.exit("gen_numbers.py: %s" % e)
    solvers = SOLVERS + (["golem"] if rows and "golem" in fieldnames else [])

    toolchain = {}
    with open(os.path.join(results_dir, "toolchain.txt"), encoding="utf-8") as f:
        for line in f:
            if ":" in line:
                k, v = line.split(":", 1)
                toolchain[k.strip()] = v.strip()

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

    def existential_heads(r):
        return r["existential"] not in ("", "0")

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
    define("MaxLines", recorded(rows, "source_lines", max))
    define("NondefaultFlags", sum(bool(r["flags"].strip()) for r in rows))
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
    define("ResultsCommit", toolchain.get("invargent", "?")[:7])
    define("ResultsDate", toolchain.get("date", "?")[:10])
    define("ResultsMachine", toolchain.get("machine", "?").split(",", 1)[-1].strip())
    define("ZthreeVersion", re.sub(r"^Z3 version (\S+).*", r"\1", toolchain.get("spacer", "?")))
    define("EldaricaVersion", toolchain.get("eldarica", "?").replace("Eldarica v", ""))
    define("GolemVersion", toolchain.get("golem", TBD).removeprefix("Golem "))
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

    out = args.out
    with open(os.path.join(out, "numbers.tex"), "w", encoding="utf-8") as f:
        f.write("% Generated by gen_numbers.py from bench/results/results.csv. Do not edit.\n")
        for name, value in macros:
            f.write("\\newcommand{\\N%s}{%s}\n" % (name, value))

    def cell(v):
        return {"sat": "sat", "timeout": "t/o", "unknown": "unk.", "": "--"}.get(v, v)

    # A solver that ran has one of these verdicts; any other cell says why it
    # did not run.
    RAN = ("sat", "unsat", "unknown", "timeout", "error")

    def time(v):
        return "%.2f" % float(v) if v else "--"

    def table_row(cells):
        return " & ".join(map(str, cells)) + r" \\" + "\n"

    solver_names = [SOLVER_NAMES[s] for s in solvers]
    n_solvers = len(solvers)
    with open(os.path.join(out, "tables.tex"), "w", encoding="utf-8") as f:
        f.write("% Generated by gen_numbers.py from bench/results/results.csv. Do not edit.\n")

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
        f.write(table_row(["", "", "", "", "\\multicolumn{%d}{c}{Solved (60\\,s)}"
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
        f.write("\\begin{tabular}{lrrrrrr%s}\n\\toprule\n" % ("l" * n_solvers))
        f.write(table_row(["", "", "\\multicolumn{4}{c}{Annotation (lines)}", "",
                           "\\multicolumn{%d}{c}{CHC solver on the export}" % n_solvers]))
        f.write("\\cmidrule(lr){3-6}\\cmidrule(lr){8-%d}\n" % (7 + n_solvers))
        f.write(table_row(["Program", "Lines", "DML", "DSolve", "LH", "\\tool",
                           "Time (s)", *solver_names]))
        f.write("\\midrule\n")
        for p in MAIN:
            r, d, l = by_name[p], dsolve[p], liquid[p]
            f.write(table_row([
                tex(d[0]), d[2], d[4], d[6], l[3], r["annotations"], time(r["infer_time"]),
                *(cell(r[s]) for s in solvers)]))
        f.write("\\midrule\n")
        f.write(table_row([
            "Total",
            sum(int(dsolve[p][2]) for p in MAIN),
            sum(int(dsolve[p][4]) for p in MAIN),
            sum(int(dsolve[p][6]) for p in MAIN),
            sum(int(liquid[p][3]) for p in MAIN),
            sum(int(by_name[p]["annotations"]) for p in MAIN),
            *([""] * (1 + n_solvers))]))
        f.write("\\bottomrule\n\\end{tabular}}\n\n")

        f.write("\\newcommand{\\FullTable}{%\n")
        f.write("\\begin{longtable}{llllrrrr%s}\n\\toprule\n" % ("l" * n_solvers))
        head = table_row(["Program", "Tier", "\\tool", "Exp.", "Ann.", "Time", "Preds",
                          "Ex.\\,h.", *solver_names]) + "\\midrule\n"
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
                "\\texttt{%s}" % tex(r["program"]), r["tier"], row_verdict,
                r["expected_type"] if acc else "--", r["annotations"],
                time(r["infer_time"]), r["predicates"] or "--",
                r["existential"] or "--", *solver_cells]))
        f.write("\\end{longtable}}\n")


if __name__ == "__main__":
    main()

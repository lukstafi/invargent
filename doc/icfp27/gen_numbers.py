#!/usr/bin/env python3
"""Generate numbers.tex and tables.tex for the paper from the benchmark table.

Every number the paper cites about the evaluation is a macro defined here, so
that rerunning bench/evaluate.py and then this script refreshes the paper.

    python3 doc/icfp27/gen_numbers.py           # from the repository root
    dune build @paper                        # the same, then the PDF

Inputs: bench/results/results.csv, bench/results/toolchain.txt,
bench/dsolve.tsv, bench/liquidhaskell.tsv, examples/*.gadt and
examples/*.gadti.target.
"""
import argparse
import csv
import os
import re
import statistics
import sys

TIERS = ["dsolve", "gadt", "sprint"]
TIER_NAMES = {"dsolve": "DSolve", "gadt": "GADT", "sprint": "Sprint", "all": "All"}
SOLVERS = ["spacer", "spacer_int", "eldarica"]
SOLVER_NAMES = {"spacer": "Spacer (Real)", "spacer_int": "Spacer (Int)",
                "eldarica": "Eldarica (Int)"}
# The rows of Table 1 of the Liquid Types paper, in its order.
MAIN = ["liquid_dotprod", "liquid_bcopy", "liquid_bsearch", "liquid_queen",
        "liquid_isort", "liquid_tower", "liquid_matmult", "liquid_heapsort",
        "liquid_fft", "liquid_simplex", "liquid_gauss"]
# Checker rejections that the solver refutes, read off issues #37 and #38 for
# the results at REFUTED_AT. The CSV keeps only the first line of the checker's
# message, which does not say for every program whether an obligation was
# refuted or left undecided, and a rerun can change the verdict of a program
# without changing its name. So for results at another commit the two counts
# are left open until bench/evaluate.py records the verdict itself.
REFUTED_AT = "facc6d2"
REFUTED = ["constructor_value_bounds", "joint_native_guard", "lattice_guard",
           "moving_native_menu", "reflected_result_key", "separated_result_keys"]


def tex(s):
    return s.replace("_", r"\_")


def brk(s):
    """A program name that may break after an underscore."""
    return s.replace("_", r"\_\allowbreak ")


def word(n):
    """A macro-name suffix for a count: letters only."""
    return "".join("abcdefghij"[int(d)] for d in str(n))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default=os.path.join(os.path.dirname(__file__), "..", ".."))
    ap.add_argument("--out", default=os.path.dirname(__file__) or ".")
    args = ap.parse_args()
    root = args.root

    def path(*parts):
        return os.path.join(root, *parts)

    rows = list(csv.DictReader(open(path("bench", "results", "results.csv"), encoding="utf-8")))
    by_name = {r["program"]: r for r in rows}
    # bench/evaluate.py writes a solver's columns only when the solver is
    # installed. A table without one of them is not the table of the paper.
    missing = [s for s in SOLVERS if rows and s not in rows[0]]
    if missing:
        sys.exit("gen_numbers.py: results.csv has no column for %s: rerun "
                 "bench/evaluate.py with every solver installed (bench/setup.sh)"
                 % ", ".join(missing))

    def src(p):
        with open(path("examples", p + ".gadt"), encoding="utf-8") as f:
            return f.read()

    def target(p):
        f = path("examples", p + ".gadti.target")
        if not os.path.exists(f):
            return ""
        with open(f, encoding="utf-8") as h:
            return h.read()

    def loc(p):
        return sum(1 for l in src(p).splitlines() if l.strip())

    toolchain = {}
    for line in open(path("bench", "results", "toolchain.txt"), encoding="utf-8"):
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
        return any(r[s] == "sat" for s in SOLVERS)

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
            "existential_types": sum(
                bool(re.search(r"^val[^\n]*(\n {3}[^\n]*)*∃", target(r["program"]), re.M))
                for r in acc if r["expected_type"] == "yes"),
            "markers": sum(bool(re.search(r"\b(efunction|ematch|eif)\b", src(r["program"])))
                           for r in acc),
            "hints": sum(bool(re.search(r"\bassert\s+(num|type)\b", src(r["program"])))
                         for r in acc),
            "lines": sum(loc(r["program"]) for r in rs),
            "median_time": statistics.median(float(r["infer_time"]) for r in acc),
            "max_time": max(float(r["infer_time"]) for r in acc),
            "over_ten": sum(float(r["infer_time"]) > 10 for r in acc),
            "definitions": sum(len(re.findall(r"^val ", target(r["program"]), re.M))
                               for r in acc if r["expected_type"] == "yes"),
        }
        for s_name in SOLVERS:
            s[s_name] = sum(r[s_name] == "sat" for r in chc(rs))
            s[s_name + "_model"] = sum(r[s_name + "_model"] == "passes" for r in chc(rs))
        for k, v in s.items():
            name = T + "".join(w.capitalize() for w in k.split("_"))
            define(name, "%.2f" % v if isinstance(v, float) else v)

    cr = [r for r in rows if r["invargent"] == "checker rejects"]
    refuted = [r for r in cr if r["program"] in REFUTED]
    if toolchain.get("invargent", "").startswith(REFUTED_AT):
        define("CheckerRefuted", len(refuted))
        define("CheckerUndecided", len(cr) - len(refuted))
    else:
        print("gen_numbers.py: the refuted/undecided split is verified for %s only; "
              "left open" % REFUTED_AT, file=sys.stderr)
        define("CheckerRefuted", r"\tbd")
        define("CheckerUndecided", r"\tbd")
    define("MaxLines", max(loc(r["program"]) for r in rows))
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
    define("ResultsCommit", toolchain.get("invargent", "?")[:7])
    define("ResultsDate", toolchain.get("date", "?")[:10])
    define("ResultsMachine", toolchain.get("machine", "?").split(",", 1)[-1].strip())
    define("ZthreeVersion", re.sub(r"^Z3 version (\S+).*", r"\1", toolchain.get("spacer", "?")))
    define("EldaricaVersion", toolchain.get("eldarica", "?").replace("Eldarica v", ""))

    # The DSolve table.
    dsolve = {}
    for line in open(path("bench", "dsolve.tsv"), encoding="utf-8"):
        if line.startswith("#") or not line.strip():
            continue
        f = line.rstrip("\n").split("\t")
        dsolve[f[1]] = f
    liquid = {}
    for line in open(path("bench", "liquidhaskell.tsv"), encoding="utf-8"):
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
    define("AllUnexpected", summary["all"]["accepted"] - summary["all"]["expected"])
    define("MainMarkers", sum(bool(re.search(r"\b(efunction|ematch|eif)\b", src(p))) for p in MAIN))
    for s_name in SOLVERS:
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

    with open(os.path.join(out, "tables.tex"), "w", encoding="utf-8") as f:
        f.write("% Generated by gen_numbers.py from bench/results/results.csv. Do not edit.\n")

        f.write("\\newcommand{\\SummaryTable}{%\n")
        f.write("\\begin{tabular}{lrrrrrrr}\n\\toprule\n")
        f.write("Tier & Programs & Lines & Accepted & Expected type & No annotation"
                " & Checker rejects & Search fails \\\\\n\\midrule\n")
        for tier in TIERS + ["all"]:
            s = summary[tier]
            if tier == "all":
                f.write("\\midrule\n")
            f.write("%s & %d & %d & %d & %d & %d & %d & %d \\\\\n" % (
                TIER_NAMES[tier], s["programs"], s["lines"], s["accepted"], s["expected"],
                s["unannotated"], s["checker"], s["rejects"] + s["timeout"]))
        f.write("\\bottomrule\n\\end{tabular}}\n\n")

        f.write("\\newcommand{\\ChcTable}{%\n")
        f.write("\\begin{tabular}{lrrrrrrrr}\n\\toprule\n")
        f.write(" & & & & \\multicolumn{3}{c}{Solved (60\\,s)} & & \\\\\n"
                "\\cmidrule(lr){5-7}\n")
        f.write("Tier & Numeric & Not CHC & CHC & Spacer (Real) & Spacer (Int)"
                " & Eldarica (Int) & Any & None \\\\\n\\midrule\n")
        for tier in TIERS + ["all"]:
            s = summary[tier]
            if tier == "all":
                f.write("\\midrule\n")
            f.write("%s & %d & %d & %d & %d & %d & %d & %d & %d \\\\\n" % (
                TIER_NAMES[tier], s["with_predicates"], s["exhead"] + s["quantbody"], s["chc"],
                s["spacer"], s["spacer_int"], s["eldarica"], s["any"], s["none"]))
        f.write("\\bottomrule\n\\end{tabular}}\n\n")

        f.write("\\newcommand{\\DsolveTable}{%\n")
        f.write("\\begin{tabular}{lrrrrrrlll}\n\\toprule\n")
        f.write(" & & \\multicolumn{4}{c}{Annotation (lines)} & & \\multicolumn{3}{c}{CHC solver"
                " on the export} \\\\\n\\cmidrule(lr){3-6}\\cmidrule(lr){8-10}\n")
        f.write("Program & Lines & DML & DSolve & LH & \\tool & Time (s) & Spacer"
                " & Spacer (Int) & Eldarica \\\\\n\\midrule\n")
        for p in MAIN:
            r, d, l = by_name[p], dsolve[p], liquid[p]
            f.write("%s & %s & %s & %s & %s & %s & %s & %s & %s & %s \\\\\n" % (
                tex(d[0]), d[2], d[4], d[6], l[3], r["annotations"], time(r["infer_time"]),
                cell(r["spacer"]), cell(r["spacer_int"]), cell(r["eldarica"])))
        f.write("\\midrule\nTotal & %d & %d & %d & %d & %d & & & & \\\\\n" % (
            sum(int(dsolve[p][2]) for p in MAIN), sum(int(dsolve[p][4]) for p in MAIN),
            sum(int(dsolve[p][6]) for p in MAIN), sum(int(liquid[p][3]) for p in MAIN),
            sum(int(by_name[p]["annotations"]) for p in MAIN)))
        f.write("\\bottomrule\n\\end{tabular}}\n\n")

        f.write("\\newcommand{\\FullTable}{%\n")
        f.write("\\begin{longtable}{llllrrrrlll}\n\\toprule\n")
        head = ("Program & Tier & \\tool & Exp. & Ann. & Time & Preds & Ex.\\,h."
                " & Spacer & Sp.\\,(Int) & Eldarica \\\\\n\\midrule\n")
        f.write(head + "\\endfirsthead\n\\toprule\n" + head + "\\endhead\n"
                "\\bottomrule\n\\endfoot\n")
        verdict = {"accepts": "accepts", "rejects": "search fails",
                   "checker rejects": "checker rej.", "timeout": "timeout"}
        for r in sorted(rows, key=lambda r: (TIERS.index(r["tier"]), r["program"])):
            acc = r["invargent"] == "accepts"
            solver_cells = [cell(r[s]) if r[s] in RAN else "--"
                            for s in SOLVERS]
            f.write("\\texttt{%s} & %s & %s & %s & %s & %s & %s & %s & %s & %s & %s \\\\\n" % (
                tex(r["program"]), r["tier"], verdict[r["invargent"]],
                r["expected_type"] if acc else "--", r["annotations"],
                time(r["infer_time"]), r["predicates"] or "--",
                r["existential"] or "--", *solver_cells))
        f.write("\\end{longtable}}\n")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Tabulate InvarGenT against CHC solvers on the benchmark set of #17.

For every program in bench/programs.tsv:

1. InvarGenT infers the types, the checker of #16 checks them, and the
   constraint is exported as constrained Horn clauses (-horn). Recorded:
   whether the program is accepted, the time, whether the inferred
   signature is the expected one (the .gadti.target), and how many type
   annotations the source has.
2. Each installed CHC solver runs on the exported clauses. Recorded: sat,
   unsat, unknown or timeout, and the time. Programs whose clauses have an
   existential head or a quantified body are not ordinary CHC and are
   recorded as such.
3. A solution a solver returns is checked by InvarGenT (-horn_model), with
   an independent solver process.

Outputs go to bench/results/: results.csv, results.md and toolchain.txt.

The CSV records a checker verdict on success with checking enabled or
from a line beginning "Checker: [refuted] " or "Checker: [undecided] ".
Other diagnostics supply no verdict. The source metrics count nonblank
lines and the tokens efunction, ematch, eif, assert num and assert type
outside nested comments and strings. The signature metrics read only
top-level val blocks of the generated .gadti, with indented continuation
lines, and recognise the printed ∃. These scans do not parse terms or
types, or read a target signature for metrics.

With --ablation, the script instead runs InvarGenT alone with each proposal
strategy switched off in turn (-disable), and writes ablation.csv and
ablation.md: per strategy, the programs whose verdict or inferred type
changes, and per program, the strategies it needs.

Only the Python standard library is needed.

With --entry any the script compares two starting points instead. Each
ordinary CHC problem is exported a second time with -horn_entry any, which
asks for safety on every input, and the same solvers run on it. The
verdicts are set beside those of the default export and beside InvarGenT's
own answer, and go to entry_any.csv and entry_any.md; the files of the
default run are left alone. The comparison reads the InvarGenT Horn
export's header and clause lines, top-level `val` signatures for display,
and checker diagnostics for the answer cross-check. It displays root
preconditions only for names with a single signature. A passing `any`
check predicts sat. Only a passing default check and reported failures
at entry obligations predict unsat. An export is usable once its clause
counts and final check-sat are present. A completed run without a usable
`any` export gets one retry, and a timed-out run is recorded as incomplete.
The comparison uses the solver's verdict line and checks models through
`-horn_model`. It does not infer predictions from source annotations, parse
arbitrary SMT-LIB, or validate an unsat certificate.
"""
import argparse
import concurrent.futures
import csv
import datetime
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EXAMPLES = os.path.join(ROOT, "examples")
EXE = os.path.join(ROOT, "_build", "default", "src", "Main.exe")


def run(cmd, timeout, cwd=None, stdin=None):
    """Run a command; return (status, stdout+stderr, seconds). The status
    is the exit code, or None on a timeout."""
    start = time.monotonic()
    try:
        p = subprocess.run(cmd, cwd=cwd, input=stdin, capture_output=True,
                           text=True, timeout=timeout)
        return p.returncode, p.stdout + p.stderr, time.monotonic() - start
    except subprocess.TimeoutExpired as e:
        out = (e.stdout or b"")
        out = out.decode() if isinstance(out, bytes) else out
        return None, out, time.monotonic() - start


def first_line(cmd):
    try:
        out = subprocess.run(cmd, capture_output=True, text=True, timeout=30)
        text = (out.stdout or out.stderr).strip()
        return text.splitlines()[0] if text else "?"
    except (OSError, subprocess.TimeoutExpired):
        return "not installed"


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
        "stdin": lambda path: open(path).read() + "\n(get-model)\n",
    },
    # The same solver on the integer reading separates the solver from the
    # encoding.
    "spacer_int": {
        "int": True, "model": True, "existential": False, "own_limit": True,
        "exe": "z3",
        "version": ["z3", "--version"],
        "cmd": lambda path, limit: ["z3", "-T:%d" % limit, "fp.engine=spacer", "-in"],
        "stdin": lambda path: open(path).read() + "\n(get-model)\n",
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


def undecided_or(status, out):
    r"""The outcome of a check by InvarGenT.

    >>> undecided_or(2, "Checker: [refuted] 2 obligations fail:\n    solver answered unknown")
    'fails'
    """
    if status == 0:
        return "passes"
    if status is None:
        return "timeout"
    rejection = CHECKER_REJECTION.search(out)
    if rejection and rejection.group(1) == "undecided":
        return "undecided"
    return "fails"


def normalize(text):
    return re.sub(r"\s+", " ", text).strip()


ANNOT = re.compile(r"^\s*let\s+(rec\s+)?[\w']+\s*:", re.M)


def annotations(source):
    """Type annotations on definitions written in the source."""
    return len(ANNOT.findall(source))


STRING = r'"(?:[^"\\]|\\(?:[\s\S]|\Z))*(?:"|\Z)'
CODE_GAP = re.compile(r"\(\*|" + STRING)
COMMENT_TOKEN = re.compile(
    r"\(\*|\*\)|" + STRING + r"""|''|'(?:[^'\\]|\\(?:[0-9]{3}|x[0-9a-fA-F]{2}|.))'"""
)
MARKER = re.compile(r"(?<![\w'])(?:efunction|ematch|eif)(?![\w'])")
ASSERTION = re.compile(r"(?<![\w'])assert\s+(?:num|type)(?![\w'])")
VALUE_SIGNATURE = re.compile(r"^val(?=[ \t\n])[^\n]*(?:\n[ \t]+[^\n]*)*", re.M)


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
    depth = end = offset = 0
    while True:
        tokens = COMMENT_TOKEN if depth else CODE_GAP
        match = tokens.search(source, offset)
        if match is None:
            break
        offset = match.end()
        token = match.group()
        if depth == 0:
            parts.append(source[end:match.start()])
            start = match.start()
        if token.startswith('"') and depth == 0:
            parts.append('"' + "\n" * token.count("\n"))
            end = match.end()
        elif token == "(*":
            depth += 1
        elif token == "*)" and depth:
            depth -= 1
            if depth == 0:
                end = match.end()
                parts.append(" " + "\n" * source.count("\n", start, end))
    if depth == 0:
        parts.append(source[end:])
    return "".join(parts)


HEADER = {
    "rules": re.compile(r"; Clauses: (\d+) rules, (\d+) queries"),
    "existential": re.compile(r"; Existential heads: (\d+)"),
    "quantified": re.compile(r"; Quantified bodies: (\d+)"),
    "predicates": re.compile(r"^; (?:pre|inv|post)_", re.M),
}


def horn_stats(path):
    text = open(path).read()
    m = HEADER["rules"].search(text)
    return {
        "predicates": len(HEADER["predicates"].findall(text)),
        "rules": int(m.group(1)) if m else 0,
        "queries": int(m.group(2)) if m else 0,
        "existential": int(HEADER["existential"].search(text).group(1)),
        "quantified": int(HEADER["quantified"].search(text).group(1)),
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
        status, out, secs = run(spec["cmd"](path, args.chc_timeout),
                                args.chc_timeout + (10 if spec["own_limit"] else 0),
                                cwd=work,
                                stdin=spec["stdin"](path))
        v = verdict(out, status)
        res[col] = v
        res[col + "_time"] = "%.2f" % secs
        if v == "sat" and spec["model"]:
            model = os.path.join(work, col + ".model")
            with open(model, "w") as f:
                f.write(out)
            status, out, _ = run(
                [EXE, "-no_verif", "-no_ml", "-no_sig", "-horn_model",
                 col + ".model"] + entry + (["-horn_int"] if spec["int"] else [])
                + flags + [gadt],
                args.infer_timeout, cwd=work)
            res[col + "_model"] = undecided_or(status, out)


ENTRIES = re.compile(r"^; Entries \(-horn_entry \w+\): (.*)$", re.M)
# A toplevel signature of the .gadti, and the constraint of its scheme.
VAL = re.compile(r"^val ([\w']+) :\s*(?:∀[^\[.]*(?:\[([^\]]*)\])?\.)?", re.M)


def root_preconditions(horn, gadti):
    """The roots the export gives an entry, and for each one with a
    constrained scheme, the constraint as the signature prints it."""
    m = ENTRIES.search(open(horn).read())
    roots = [] if not m or m.group(1) == "none" else m.group(1).split(", ")
    vals = VAL.findall(open(gadti).read()) if os.path.exists(gadti) else []
    pres = []
    for root in dict.fromkeys(roots):
        same = [phi for name, phi in vals if name == root]
        # The export names roots without a definition location.
        if len(same) == 1 and same[0]:
            pres.append("%s: %s" % (root, normalize(same[0])))
    return roots, pres


def clauses_of(path):
    return [l for l in open(path).read().splitlines() if not l.startswith("; Entries")]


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


def complete_horn(path):
    """Recognise the header counts and final command of InvarGenT's export."""
    if not os.path.exists(path):
        return False
    with open(path) as f:
        text = f.read()
    return text.rstrip().endswith("\n(check-sat)") and all(
        HEADER[key].search(text) for key in ("rules", "existential", "quantified"))


def export(cmd, path, res, args, work):
    """Retry a completed run that leaves no usable export. Record timeouts."""
    status, out, _ = run(cmd, args.infer_timeout, cwd=work)
    complete = complete_horn(path)
    if not complete:
        if status is not None:
            # A partial first file cannot count as the second run's export.
            if os.path.exists(path):
                os.unlink(path)
            status, out, _ = run(cmd, args.infer_timeout, cwd=work)
            complete = complete_horn(path)
        note = "%s: %s" % (os.path.basename(path),
                           "exported on a second try" if complete else "no complete export")
        previous = res.get("any_export_note")
        res["any_export_note"] = previous + "; " + note if previous else note
    return status, out, complete


def entry_any(res, name, st, horn, solvers, flags, work, args):
    """The same problem with every root started from every input
    (-horn_entry any): InvarGenT's answer checked against it, and the
    solvers run on it."""
    gadt = name + ".gadt"
    entry = ["-horn_entry", "any"]
    base = [EXE, "-no_verif", "-no_ml", "-no_sig"] + entry
    horn_any = os.path.join(work, name + ".any.smt2")
    horn_any_int = os.path.join(work, name + ".any.int.smt2")
    # InvarGenT's answer solves these clauses only when the precondition it
    # inferred for every root holds of every input.
    status, out, complete = export(
        base + ["-horn", name + ".any.smt2", "-horn_check_answer"] + flags + [gadt],
        horn_any, res, args, work)
    if not complete:
        res["any_export"] = "error"
        for s in solvers:
            res["any_" + s] = "error"
        return
    res["any_answer_solves"] = undecided_or(status, out)
    res["any_answer_stops_at"] = checker_items(out)
    st_any = horn_stats(horn_any)
    res["any_export"] = ("not CHC" if st_any["existential"] or st_any["quantified"]
                         else "ok")
    roots, pres = root_preconditions(horn_any, os.path.join(work, name + ".gadti"))
    res["roots"] = ", ".join(roots)
    res["root_preconditions"] = "; ".join(pres)
    res["entries_differ"] = "yes" if clauses_of(horn) != clauses_of(horn_any) else "no"
    res["any_expected"] = expected(res, "")
    if any(SOLVERS[s]["int"] for s in solvers):
        status, out, complete = export(
            base + ["-horn_int", "-horn", name + ".any.int.smt2", "-horn_check_answer"]
            + flags + [gadt], horn_any_int, res, args, work)
        if complete:
            res["any_answer_solves_int"] = undecided_or(status, out)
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


def evaluate(row, args, solvers):
    name, tier, flags, note = row
    flags = flags.split()
    work = tempfile.mkdtemp(prefix="invargent-bench-")
    res = {"program": name, "tier": tier, "flags": " ".join(flags), "note": note}
    try:
        src = os.path.join(EXAMPLES, name + ".gadt")
        shutil.copy(src, work)
        gadt = name + ".gadt"
        source = open(os.path.join(work, gadt)).read()
        code = without_comments_and_strings(source)
        res["annotations"] = annotations(source)
        res["source_lines"] = sum(bool(line.strip()) for line in source.splitlines())
        res["existential_markers"] = len(MARKER.findall(code))
        res["assertion_hints"] = len(ASSERTION.findall(code))
        status, out, secs = run(
            [EXE, "-no_verif", "-no_ml", "-horn", name + ".smt2"] + flags + [gadt],
            args.infer_timeout, cwd=work)
        res["infer_time"] = "%.2f" % secs
        if status is None:
            res["invargent"] = "timeout"
        elif status != 0:
            rejection = CHECKER_REJECTION.search(out)
            checker = [l for l in out.splitlines() if l.startswith("Checker:")]
            res["invargent"] = "checker rejects" if checker else "rejects"
            res["detail"] = (checker or out.strip().splitlines()[-1:] or [""])[0][:160]
            if rejection:
                res["checker_verdict"] = rejection.group(1)
                res["detail"] = rejection.group()[:160]
        else:
            res["invargent"] = "accepts"
            if "-no_check" not in flags:
                res["checker_verdict"] = "accepted"
            target = os.path.join(EXAMPLES, name + ".gadti.target")
            got = os.path.join(work, name + ".gadti")
            signature = open(got).read() if os.path.exists(got) else None
            if signature is not None:
                vals = VALUE_SIGNATURE.findall(without_comments_and_strings(signature))
                res["definitions"] = len(vals)
                res["existential_signature"] = int(any("∃" in val for val in vals))
            # The examples #38 turned into rejections have no target, so
            # an acceptance of one is recorded rather than compared.
            if not os.path.exists(target):
                res["expected_type"] = "no target"
            else:
                res["expected_type"] = ("yes" if signature is not None and
                                        normalize(signature) ==
                                        normalize(open(target).read()) else "no")
        horn = os.path.join(work, name + ".smt2")
        if res["invargent"] != "accepts" or not os.path.exists(horn):
            return res
        st = horn_stats(horn)
        res.update({k: st[k] for k in st})
        horn_int = os.path.join(work, name + ".int.smt2")
        if st["predicates"] and any(SOLVERS[s]["int"] for s in solvers):
            # The integer reading, and InvarGenT's answer checked against it.
            status, out, _ = run(
                [EXE, "-no_verif", "-no_ml", "-no_sig", "-horn_int", "-horn",
                 name + ".int.smt2", "-horn_check_answer"] + flags + [gadt],
                args.infer_timeout, cwd=work)
            if args.entry == "any" and not complete_horn(horn_int):
                horn_int = None
            else:
                res["answer_solves_int"] = undecided_or(status, out)
        if st["predicates"]:
            # InvarGenT's own answer must solve the clauses: the export asks
            # no more than the problem InvarGenT solved.
            status, out, _ = run(
                [EXE, "-no_verif", "-no_ml", "-no_sig", "-horn_check_answer"]
                + flags + [gadt], args.infer_timeout, cwd=work)
            res["answer_solves"] = undecided_or(status, out)
        solve(res, "", [], st, horn, horn_int, solvers, flags, gadt, work, args)
        if args.entry == "any" and st["predicates"] \
                and not (st["existential"] or st["quantified"]):
            entry_any(res, name, st, horn, solvers, flags, work, args)
        return res
    finally:
        if not args.keep:
            shutil.rmtree(work, ignore_errors=True)
        else:
            res["workdir"] = work


# The ablation: InvarGenT alone, with each proposal strategy switched off in
# turn (-disable). The checker is off (-no_check): the question is what the
# search infers, and the checker's verdicts depend on the machine's load.
ABLATION_FLAGS = ["-no_check", "-no_verif", "-no_ml", "-reached"]
REACHED = re.compile(r"^Strategies reached: (.*)$", re.M)


def strategies():
    """The names -disable takes, as the binary lists them."""
    out = subprocess.run([EXE, "-list_strategies"], capture_output=True,
                         text=True, check=True).stdout
    return [line.split()[0] for line in out.splitlines() if line.strip()]


def infer_alone(row, args, disable):
    """One InvarGenT run on a program, with the strategies in `disable` off.
    Returns its verdict (accepts, rejects or timeout), the time, the
    normalized signature of an accepted program, the strategies the run
    reached, and the last line of a rejection."""
    name, flags = row[0], row[2].split()
    work = tempfile.mkdtemp(prefix="invargent-ablation-")
    try:
        shutil.copy(os.path.join(EXAMPLES, name + ".gadt"), work)
        status, out, secs = run(
            [EXE] + ABLATION_FLAGS + (["-disable", ",".join(disable)] if disable else [])
            + flags + [name + ".gadt"], args.infer_timeout, cwd=work)
        got = os.path.join(work, name + ".gadti")
        res = {"time": secs, "signature": None, "detail": ""}
        if status is None:
            res["verdict"] = "timeout"
        elif status < 0:
            # Killed by a signal, such as the system's memory limit: no verdict.
            res["verdict"] = "killed"
            res["detail"] = "signal %d" % -status
        elif status != 0:
            res["verdict"] = "rejects"
            # The error, without the hints printed after it.
            lines = []
            for l in out.splitlines():
                if l.startswith(("Perhaps", "To allow", "To skip")):
                    break
                if l.strip() and not REACHED.match(l):
                    lines.append(l.strip())
            res["detail"] = (lines[-1:] or [""])[0][:160]
        else:
            res["verdict"] = "accepts"
            res["signature"] = normalize(open(got).read()) if os.path.exists(got) else ""
        m = REACHED.search(out)
        # A run cut off by the time limit printed nothing: its reached set
        # is unknown.
        res["reached"] = None if m is None else [s for s in m.group(1).split(",") if s]
        return res
    finally:
        shutil.rmtree(work, ignore_errors=True)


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


def ablation(rows, args, tc):
    names = strategies()
    load_start = load_average()
    pool = concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs)

    def run_all(jobs):
        futures = {pool.submit(infer_alone, row, args, disable): key
                   for key, (row, disable) in jobs.items()}
        done = {}
        for fut in concurrent.futures.as_completed(futures):
            done[futures[fut]] = fut.result()
        return done

    # 1. The default run of every program, recording what it reached.
    base = run_all({row[0]: (row, []) for row in rows})
    for row in rows:
        b = base[row[0]]
        print("%-40s %-8s %6.2fs reached %s" % (
            row[0], b["verdict"], b["time"],
            "unknown" if b["reached"] is None else ",".join(b["reached"]) or "-"),
            file=sys.stderr)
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
        pairs[(row[0], "all")] = (row, ["all"])
    off = run_all(pairs)
    pool.shutdown()
    # 3. Run each differing cell once more, alone: the time limit is
    #    wall-clock, so a loaded machine can turn an answer into a timeout.
    by_name = {row[0]: row for row in rows}
    cells = {}
    for (name, s), r in off.items():
        outcome = compare(base[name], r)
        if outcome != "same":
            again = compare(base[name], infer_alone(by_name[name], args, [s]))
            if again != outcome:
                outcome = "unstable (%s, then %s)" % (outcome, again)
        cells[(name, s)] = (outcome, r)
    tc = tc + ["load average (1 min): %s at the start, %s at the end, on %d cores"
               % (load_start, load_average(), os.cpu_count() or 0)]
    write_ablation(rows, names, base, cells, args, tc)


def write_ablation(rows, names, base, cells, args, tc):
    os.makedirs(args.out, exist_ok=True)
    with open(os.path.join(args.out, "ablation.csv"), "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["program", "tier", "strategy", "outcome", "time",
                    "baseline", "baseline_time", "detail"])
        for row in rows:
            b = base[row[0]]
            w.writerow([row[0], row[1], "none", b["verdict"], "%.2f" % b["time"],
                        b["verdict"], "%.2f" % b["time"],
                        "reached: " + ("unknown" if b["reached"] is None
                                       else ",".join(b["reached"]))])
            for s in names + ["all"]:
                if (row[0], s) in cells:
                    outcome, r = cells[(row[0], s)]
                    w.writerow([row[0], row[1], s, outcome, "%.2f" % r["time"],
                                b["verdict"], "%.2f" % b["time"], r["detail"]])
    header = tc + [
        "strategies: " + ", ".join(names),
        "limit: InvarGenT %d s per run, %d runs in parallel" % (args.infer_timeout, args.jobs),
        "InvarGenT runs alone, with `-no_check`: the question is what the search "
        "infers, and the checker's verdicts depend on the machine's load.",
        "the time limit is wall-clock, so on a loaded machine a run can time out "
        "that would finish on a quiet one. Only verdicts and types are claimed; "
        "the times are not comparable across rows, nor with `results.md`.",
        "every strategy is switched off on every program (`--ablation-full`)."
        if args.ablation_full else
        "a program runs only with the strategies its default run reached; a "
        "switch the run never read cannot change it. A program whose default "
        "run times out has no verdict to compare with, and is not ablated."]
    render_ablation(args.out, header)


def recheck_timeouts(args):
    """Run every timed-out cell of ablation.csv again, alone, and record both
    outcomes. A cell that finishes the second time takes that verdict."""
    path = os.path.join(args.out, "ablation.csv")
    records = list(csv.DictReader(open(path)))
    by_name = {}
    for line in open(os.path.join(ROOT, "bench", "programs.tsv")):
        if not line.startswith("#") and line.strip():
            fields = (line.rstrip("\n").split("\t") + ["", "", "", ""])[:4]
            by_name[fields[0]] = fields
    timed_out = lambda r: any(w in r["outcome"] or r["baseline"] == w
                              for w in ("timeout", "killed"))
    # Rerun with the limit of the run that wrote the table.
    prior_header = ablation_header(args.out)
    recorded = recorded_strategies(prior_header)
    names = strategies()
    if recorded != names:
        sys.exit("ablation.csv was written with a different strategy registry; "
                 "re-run --ablation instead of --recheck")
    m = re.search(r"limit: InvarGenT (\d+) s", "\n".join(prior_header))
    if m:
        args.infer_timeout = int(m.group(1))
    programs = []
    for r in records:
        if timed_out(r) and r["program"] not in programs:
            programs.append(r["program"])
    load_start = load_average()
    count = 0
    for name in programs:
        row = by_name[name]
        # The default run again, for the signature the rechecked cells are
        # compared with.
        base = infer_alone(row, args, [])
        for r in records:
            if r["program"] != name or not timed_out(r):
                continue
            # A default run that times out again leaves nothing to compare
            # with: the program is not ablated, and its cells are not rerun.
            if base["verdict"] in ("timeout", "killed") and r["strategy"] != "none":
                continue
            count += 1
            if r["strategy"] == "none":
                again, outcome = base, base["verdict"]
            else:
                again = infer_alone(row, args, [r["strategy"]])
                outcome = compare(base, again)
            print("%-40s %-22s %s -> %s" % (name, r["strategy"], r["outcome"], outcome),
                  file=sys.stderr)
            r["first_outcome"] = r["outcome"]
            r["outcome"] = outcome
            r["time"] = "%.2f" % again["time"]
            if r["strategy"] == "none":
                r["baseline"] = outcome
                r["detail"] = "reached: " + ("unknown" if base["reached"] is None
                                             else ",".join(base["reached"]))
        if base["verdict"] in ("timeout", "killed"):
            continue
        for r in records:
            if r["program"] == name:
                r["baseline"] = base["verdict"]
        # A default run that finishes now, where it timed out before, has no
        # strategy cells yet: run the strategies it reached, and all of them.
        if not any(r["program"] == name and r["strategy"] != "none" for r in records):
            at = max(i for i, r in enumerate(records) if r["program"] == name)
            for s in (base["reached"] if base["reached"] is not None else names) + ["all"]:
                again = infer_alone(row, args, [s])
                count += 1
                at += 1
                records.insert(at, {
                    "program": name, "tier": row[1], "strategy": s,
                    "outcome": compare(base, again), "time": "%.2f" % again["time"],
                    "baseline": base["verdict"], "baseline_time": "%.2f" % base["time"],
                    "detail": again["detail"], "first_outcome": "not run"})
    fields = ["program", "tier", "strategy", "outcome", "time", "baseline",
              "baseline_time", "detail", "first_outcome"]
    with open(path, "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=fields, extrasaction="ignore")
        w.writeheader()
        for r in records:
            w.writerow(r)
    header = ablation_header(args.out) + [
        "recheck (`--recheck`): %d cells that timed out were run again, one at a "
        "time, on %s; load average %s at the start, %s at the end"
        % (count, datetime.datetime.now().isoformat(timespec="seconds"),
           load_start, load_average())]
    render_ablation(args.out, header)


def ablation_header(out):
    """The header lines of an ablation.md written before, for --ablation-render."""
    lines = []
    for line in open(os.path.join(out, "ablation.md")):
        if line.startswith("- "):
            lines.append(line[2:].rstrip("\n"))
        elif lines:
            break
    return lines


def recorded_strategies(header):
    """The strategy list recorded in an ablation.md header, or None for older runs."""
    for line in header:
        if line.startswith("strategies: "):
            return [s.strip() for s in line[len("strategies: "):].split(",") if s.strip()]
    return None


def invargent_rev():
    """The commit string written to the header of results.md and ablation.md."""
    git = lambda *a: subprocess.run(["git"] + list(a), cwd=ROOT,
                                    capture_output=True, text=True).stdout.strip()
    return git("rev-parse", "HEAD") + (
        " (uncommitted changes)" if git("status", "--porcelain", "--", "src") else "")


def header_matches_head(header):
    """Whether the header's invargent commit matches the current checkout."""
    rev = next((l[len("invargent: "):].strip() for l in header
                if l.startswith("invargent: ")), None)
    return rev == invargent_rev()


def render_ablation(out_dir, header):
    """Write ablation.md from ablation.csv. The header lines name the commit,
    the machine and the limits of the run that wrote the CSV."""
    # The strategies of the run are those its CSV names; the binary, when
    # built, adds its descriptions and the strategies no program reached.
    try:
        listing = subprocess.run([EXE, "-list_strategies"], capture_output=True,
                                 text=True).stdout.splitlines()
    except OSError:
        listing = []
    doc = dict(l.split(None, 1) for l in listing if l.strip())
    names = []
    progs, tier, base, cells = [], {}, {}, {}
    for r in csv.DictReader(open(os.path.join(out_dir, "ablation.csv"))):
        if r["strategy"] == "none":
            progs.append(r["program"])
            tier[r["program"]] = r["tier"]
            reached = r["detail"][len("reached: "):]
            base[r["program"]] = {
                "verdict": r["outcome"], "time": float(r["time"]),
                "reached": None if reached == "unknown"
                else [s for s in reached.split(",") if s]}
        else:
            if r["strategy"] != "all" and r["strategy"] not in names:
                names.append(r["strategy"])
            first = r.get("first_outcome") or ""
            cells[(r["program"], r["strategy"])] = r["outcome"] + (
                "" if not first else ", rechecked" if first == r["outcome"]
                else ", run when the default finished" if first == "not run"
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
    elif header_matches_head(header):
        names = list(doc) + [s for s in names if s not in doc]
    else:
        print("Warning: ablation.csv has no recorded strategy list and comes "
              "from another commit; omitting strategies not present in the CSV.",
              file=sys.stderr)
        names = [s for s in doc if s in names] + [s for s in names if s not in doc]
    outside = [p for p in progs if base[p]["verdict"] in ("timeout", "killed")]
    progs = [p for p in progs if p not in outside]
    changed_cell = lambda p, s: not cells.get((p, s), "same").startswith(("same", "killed"))
    # The programs whose default run consulted each strategy; a default run
    # cut off by the time limit counts for every strategy.
    reached = {s: [p for p in progs if base[p]["reached"] is None
                   or s in base[p]["reached"]] for s in names}
    changed = {s: [p for p in progs if changed_cell(p, s)] for s in names + ["all"]}
    needs = {p: [s for s in names if changed_cell(p, s)] for p in progs}
    affected = [p for p in progs if needs[p] or changed_cell(p, "all")]
    # A killed run gives no verdict: such a program is not counted unchanged.
    killed_cell = lambda p, s: cells.get((p, s), "").startswith("killed")
    inconclusive = [p for p in progs
                    if any(killed_cell(p, s) for s in names + ["all"])]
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
            "shows the rows where two strategies cover for each other.", "",
            "Not switched: the call openings at two endpoints, at the hull and at the "
            "components (`Endpoints`, `Result_keys`), which #38 removes. They stay on "
            "in every run, so they can mask the effect of `exclude_bands`. Nor is the "
            "erasure of guarded arms through `impossible_guard` and "
            "`Already_excluded`, which #6 removes, but it belongs to the mode that "
            "`guard_erasure` switches off. So the `guard_erasure` row also counts "
            "the programs that rest on those two routes, and cannot be judged until "
            "#6 lands. Switches nest: `complement_proofs` is the pass that collects "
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
            "| unchanged with every strategy off | changed |"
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
            "same with each strategy off in turn and with all of them off at once. "
            "A program whose default run times out has no verdict to compare with, "
            "so it is outside the ablation"
            + (": " + ", ".join("%s (%s)" % (p, tier[p]) for p in outside)
               if outside else "") + ".", ""]
    out += ["## Strategies", "",
            "| strategy | what it proposes | programs reaching it | programs changed | changes |",
            "|---|---|---|---|---|"]
    for s in names + ["all"]:
        out.append("| %s | %s | %s | %d | %s |" % (
            s, doc.get(s, "every strategy off").strip(),
            len(reached[s]) if s in reached else len(progs), len(changed[s]),
            ", ".join("%s (%s)" % (p, cells[(p, s)]) for p in changed[s])))
    # A killed run has no verdict: its strategy is not shown to be unneeded.
    unused = [s for s in names if reached[s] and not changed[s]
              and not any(killed_cell(p, s) for p in progs)]
    unreached = [s for s in names if not reached[s]]
    out += ["", "**Needed by no program:** " + (", ".join(unused) if unused else "none")
            + ". These are reached by some program, and switching any one of them off "
            "changes no row.", "",
            "**Reached by no program:** " + (", ".join(unreached) if unreached else "none")
            + ".", ""]
    out += ["## Programs that change", "",
            "| program | tier | default run | time (s) | strategies it needs | all off |",
            "|---|---|---|---|---|---|"]
    for p in affected:
        out.append("| %s | %s | %s | %.2f | %s | %s |" % (
            p, tier[p], base[p]["verdict"], base[p]["time"],
            ", ".join("%s (%s)" % (s, cells[(p, s)]) for s in needs[p]) or "none",
            cells.get((p, "all"), "same")))
    out += ["", "Programs not listed give the same verdict and type with every "
            "strategy off, one at a time and all at once.", ""]
    with open(os.path.join(out_dir, "ablation.md"), "w") as f:
        f.write("\n".join(out))
    print("Wrote %s/ablation.{csv,md}" % out_dir, file=sys.stderr)


def toolchain(solvers):
    cpu = "?"
    if sys.platform == "darwin":
        cpu = first_line(["sysctl", "-n", "machdep.cpu.brand_string"])
    elif os.path.exists("/proc/cpuinfo"):
        m = re.search(r"model name\s*:\s*(.*)", open("/proc/cpuinfo").read())
        cpu = m.group(1) if m else "?"
    lines = [
        "date: " + datetime.datetime.now().isoformat(timespec="seconds"),
        "invargent: " + invargent_rev(),
        "ocaml: " + first_line(["ocamlfind", "ocamlopt", "-version"]),
        "machine: %s, %s, %d cores" % (platform.platform(), cpu, os.cpu_count() or 0),
    ]
    for s in SOLVERS:
        lines.append("%s: %s" % (s, first_line(SOLVERS[s]["version"])
                                 if s in solvers else "not installed"))
    return lines


COLUMNS = ["program", "tier", "invargent", "infer_time", "expected_type",
           "annotations", "predicates", "rules", "queries", "existential",
           "quantified", "answer_solves", "answer_solves_int",
           "dsolve_annotation_lines", "liquidhaskell_annotation_lines"]
METRIC_COLUMNS = ["checker_verdict", "source_lines", "existential_markers",
                  "assertion_hints", "definitions", "existential_signature"]


def liquidhaskell_table():
    """The LiquidHaskell ports' annotation counts, keyed by example, as
    bench/liquid/check.py wrote them."""
    path = os.path.join(ROOT, "bench", "liquidhaskell.tsv")
    table = {}
    if os.path.exists(path):
        for line in open(path):
            if line.startswith("#") or not line.strip():
                continue
            f = line.rstrip("\n").split("\t")
            table[f[0]] = {"port": f[1], "verdict": f[2], "lines": f[3],
                           "checked": len(f) > 4 and f[4] == "yes"}
    return table


def dsolve_table():
    """DSolve's published results, keyed by the example that translates
    each benchmark."""
    table = {}
    for line in open(os.path.join(ROOT, "bench", "dsolve.tsv")):
        if line.startswith("#") or not line.strip():
            continue
        f = line.rstrip("\n").split("\t")
        table[f[1]] = {"program": f[0], "size_lines": f[2], "dml_lines": f[4],
                       "dsolve_lines": f[6], "dsolve_chars": f[7], "time": f[8]}
    return table


def markdown(results, solvers, tc, args):
    out = ["# InvarGenT and CHC solvers on the benchmark set", ""]
    out += ["Generated by `bench/evaluate.py`. Toolchain and machine:", ""]
    out += ["- " + l for l in tc]
    out += ["- limits: InvarGenT %d s per program, each CHC solver %d s"
            % (args.infer_timeout, args.chc_timeout), ""]
    out += ["The CHC problem keeps the type shapes of InvarGenT's answer and asks for "
            "its numeric constraints. Each definition that no later definition uses "
            "starts from the precondition InvarGenT inferred for it (`-horn_entry "
            "inferred`). A solver's solution is checked by InvarGenT with a separate "
            "solver process. Spacer gets the clauses over Real. "
            + ("%s get%s the integer reading (`-horn_int`), which does not require "
               "the solution of an eliminated equation such as `2 n = k` to be an "
               "integer. " % (" and ".join(s for s in solvers if SOLVERS[s]["int"]),
                              "" if sum(SOLVERS[s]["int"] for s in solvers) > 1 else "s")
               if any(SOLVERS[s]["int"] for s in solvers) else ""), ""]
    # Summary per tier.
    out += ["## Summary", ""]
    head = ["tier", "programs", "accepted", "expected type", "no annotations",
            "answer solves clauses"]
    for s in solvers:
        head += [s + " solved", s + " solution passes"]
    out += ["| " + " | ".join(head) + " |", "|" + "---|" * len(head)]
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
        out.append("| " + " | ".join(cells) + " |")
    out += ["", "Solved counts are over the accepted programs whose clauses are "
            "ordinary CHC with at least one numeric constraint.", ""]
    # The DSolve benchmarks side by side.
    dsolve = dsolve_table()
    lh = liquidhaskell_table()
    out += ["## The DSolve benchmarks", "",
            "DSolve's columns are from Table 1 of the Liquid Types paper (PLDI 2008): "
            "the lines of manual annotation its DML version has, and the lines DSolve "
            "still needs (qualifiers beyond those it generates). Times are not comparable "
            "across machines. The LiquidHaskell column counts the lines of refinement "
            "signatures and qualifiers the port of the InvarGenT example in "
            "`bench/liquid` needs; `bench/liquid/check.py` shows that each is needed.", ""]
    head = ["program", "lines", "DML annotation", "DSolve annotation", "DSolve (s)",
            "LiquidHaskell annotation", "InvarGenT", "annotations", "InvarGenT (s)"]
    for s in solvers:
        head += [s, s + " (s)"]
    out += ["| " + " | ".join(head) + " |", "|" + "---|" * len(head)]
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
        out.append("| " + " | ".join(cells) + " |")
    out.append("")
    # Full table.
    out += ["## Programs", ""]
    head = ["program", "tier", "InvarGenT", "time (s)", "expected type",
            "annotations", "predicates", "answer solves clauses", "existential heads"]
    for s in solvers:
        head += [s, s + " (s)", "solution"]
    head += ["note"]
    out += ["| " + " | ".join(head) + " |", "|" + "---|" * len(head)]
    for r in results:
        cells = [r["program"], r["tier"], r.get("invargent", ""),
                 r.get("infer_time", ""), r.get("expected_type", ""),
                 str(r.get("annotations", "")), str(r.get("predicates", "")),
                 r.get("answer_solves", ""), str(r.get("existential", ""))]
        for s in solvers:
            cells += [r.get(s, ""), r.get(s + "_time", ""), r.get(s + "_model", "")]
        cells.append((r.get("note") or "") + ((" " + r["detail"]) if r.get("detail") else ""))
        out.append("| " + " | ".join(c.replace("|", "\\|") for c in cells) + " |")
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


def entry_any_markdown(rs, solvers, tc, args):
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
    out += ["- " + l for l in tc]
    out += ["- limits: InvarGenT %d s per program, each CHC solver %d s"
            % (args.infer_timeout, args.chc_timeout), ""]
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
    out += ["Over the reals, InvarGenT's answer solves the `any` clauses for %d "
            "problems. It solves the default clauses and reports failures only "
            "at entries under `any` for %d. If the inferred root preconditions "
            "are the weakest ones, those problems have no solution."
            % (len(agree), len(needs))
            + (" The answer gives no sat or unsat prediction for %s."
               % ", ".join("`%s`" % r["program"] for r in silent) if silent else ""), ""]
    out += ["An unsat verdict comes with no certificate that InvarGenT checks."
            + (" The integer reading weakens the clauses, so unsat on it implies "
               "unsat over the reals, and not the reverse." if ints else ""), ""]
    head = ["tier", "problems", "entry clauses change", "answer stops at an entry",
            "unsat by some solver", "unsat by every solver"]
    for s in solvers:
        head += [s + ", inferred", s + ", any"]
    out += ["| " + " | ".join(head) + " |", "|" + "---|" * len(head)]
    for tier in ["dsolve", "gadt", "sprint", "all"]:
        ts = [r for r in rs if tier == "all" or r["tier"] == tier]
        if not ts:
            continue
        cells = [tier, str(len(ts)),
                 str(sum(r.get("entries_differ") == "yes" for r in ts)),
                 str(sum(r in needs for r in ts)),
                 str(sum(r in unsat_some for r in ts)),
                 str(sum(r in unsat_all for r in ts))]
        for s in solvers:
            cells += [tally(ts, s), tally(ts, "any_" + s)]
        out.append("| " + " | ".join(cells) + " |")
    out += ["", "A solver's cell counts sat / unsat / undecided, where undecided is "
            "unknown, a timeout or an error. \"Entry clauses change\" counts the "
            "problems whose two exports differ, which happens when a root's inferred "
            "scheme has a numeric constraint. \"Answer stops at an entry\" counts "
            "those where InvarGenT's answer solves the default clauses and no longer "
            "solves the `any` clauses, over the reals.", ""]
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
        out += ["| " + " | ".join(head) + " |", "|" + "---|" * len(head)]
        for row in found:
            out.append("| " + " | ".join(c.replace("|", "\\|") for c in row) + " |")
    elif any(r.get("any_" + s) in ("sat", "unsat") for r in rs for s in solvers):
        out += ["Every definite verdict agrees with the prediction for its reading."]
    else:
        out += ["No definite verdicts to compare."]
    out.append("")
    if undecided:
        out += ["Undecided under `-horn_entry any`:", ""]
        head = ["program", "solver", "expected", "any", "inferred"]
        out += ["| " + " | ".join(head) + " |", "|" + "---|" * len(head)]
        out += ["| " + " | ".join(row) + " |" for row in undecided]
        out.append("")
    out += ["## Programs", "",
            "\"Root preconditions\" shows the constraints of roots that have one "
            "signature each. \"Answer\" is InvarGenT's "
            "answer checked against the `any` clauses over the reals"
            + (", and \"answer, Int\" against the integer reading" if ints else "")
            + ". Each solver has its verdict on the default export, then its verdict, "
            "time and checked solution under `any`.", ""]
    head = ["program", "tier", "root preconditions", "answer"] \
        + (["answer, Int"] if ints else [])
    for s in solvers:
        head += [s + ", inferred", s + ", any", "(s)", "solution"]
    out += ["| " + " | ".join(head) + " |", "|" + "---|" * len(head)]
    for r in rs:
        cells = [r["program"], r["tier"], r.get("root_preconditions", ""),
                 r.get("any_answer_solves", "")] \
            + ([r.get("any_answer_solves_int", "")] if ints else [])
        for s in solvers:
            cells += [r.get(s, ""), r.get("any_" + s, ""), r.get("any_" + s + "_time", ""),
                      r.get("any_" + s + "_model", "")]
        out.append("| " + " | ".join(c.replace("|", "\\|") for c in cells) + " |")
    return "\n".join(out) + "\n"


def write_entry_any(results, solvers, tc, args):
    """The comparison of the two entry modes: entry_any.csv and entry_any.md."""
    rs = [r for r in results if "any_export" in r]
    cols = ["program", "tier", "predicates", "rules", "queries", "roots",
            "root_preconditions", "entries_differ", "any_export", "answer_solves",
            "answer_solves_int", "any_answer_solves", "any_answer_stops_at",
            "any_expected", "any_answer_solves_int", "any_answer_stops_at_int",
            "any_expected_int"]
    for s in solvers:
        cols += [s, s + "_time", s + "_model"]
        cols += ["any_" + s + c for c in ("", "_time", "_model")]
    cols += ["any_export_note", "flags"]
    with open(os.path.join(args.out, "entry_any.csv"), "w", newline="") as f:
        for l in tc:
            f.write("# " + l + "\n")
        f.write("# limits: InvarGenT %d s per program, each CHC solver %d s\n"
                % (args.infer_timeout, args.chc_timeout))
        w = csv.DictWriter(f, fieldnames=cols, extrasaction="ignore")
        w.writeheader()
        for r in rs:
            row = dict(r)
            for field in ("any_answer_stops_at", "any_answer_stops_at_int"):
                row[field] = "; ".join(r.get(field, []))
            w.writerow(row)
    with open(os.path.join(args.out, "entry_any.md"), "w") as f:
        f.write(entry_any_markdown(rs, solvers, tc, args))
    print("Wrote %s/entry_any.{csv,md}" % args.out, file=sys.stderr)


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("programs", nargs="*", help="only these programs")
    ap.add_argument("--tier", action="append", help="only programs of this tier")
    ap.add_argument("--jobs", type=int, default=4,
                    help="programs evaluated in parallel (default 4); the checker's "
                    "time limits are wall-clock, so a loaded machine can turn a "
                    "verdict into 'undecided'")
    ap.add_argument("--infer-timeout", type=int, default=180,
                    help="seconds for one InvarGenT run (default 180)")
    ap.add_argument("--chc-timeout", type=int, default=60,
                    help="seconds for one CHC solver run (default 60)")
    ap.add_argument("--solvers", default=",".join(SOLVERS),
                    help="CHC solvers to run if installed (default: all known)")
    ap.add_argument("--entry", choices=["inferred", "any"], default="inferred",
                    help="'any' also exports each ordinary CHC problem with "
                    "-horn_entry any, runs the solvers on it, and writes "
                    "entry_any.csv and entry_any.md instead of the results files")
    ap.add_argument("--out", default=os.path.join(ROOT, "bench", "results"))
    ap.add_argument("--no-build", action="store_true")
    ap.add_argument("--keep", action="store_true", help="keep the work directories")
    ap.add_argument("--ablation", action="store_true",
                    help="run InvarGenT alone with each proposal strategy off in turn, "
                    "and write ablation.{csv,md} instead of the solver table")
    ap.add_argument("--ablation-full", action="store_true",
                    help="with --ablation, switch every strategy off on every program, "
                    "not only the ones its default run reached")
    ap.add_argument("--recheck", action="store_true",
                    help="run each timed-out cell of the ablation.csv in --out again, "
                    "alone, and rewrite the table")
    ap.add_argument("--ablation-render", action="store_true",
                    help="rewrite ablation.md from the ablation.csv in --out, "
                    "keeping the header of the run that wrote it")
    args = ap.parse_args()
    if args.entry == "any" and (args.ablation or args.ablation_full
                                or args.recheck or args.ablation_render):
        ap.error("--entry any cannot be combined with an ablation mode")
    if args.recheck:
        recheck_timeouts(args)
        return
    if args.ablation_render:
        render_ablation(args.out, ablation_header(args.out))
        return
    if args.ablation_full:
        args.ablation = True

    if not args.ablation:
        solvers = [s for s in args.solvers.split(",")
                   if s in SOLVERS and shutil.which(SOLVERS[s]["exe"])]
        if args.entry == "any" and not solvers:
            ap.error("--entry any requires at least one installed requested CHC solver")

    if not args.no_build:
        subprocess.run(["dune", "build", "src/Main.exe"], cwd=ROOT, check=True,
                       stderr=subprocess.DEVNULL)
    rows = []
    for line in open(os.path.join(ROOT, "bench", "programs.tsv")):
        if line.startswith("#") or not line.strip():
            continue
        fields = (line.rstrip("\n").split("\t") + ["", "", "", ""])[:4]
        if args.programs and fields[0] not in args.programs:
            continue
        if args.tier and fields[1] not in args.tier:
            continue
        rows.append(fields)
    if args.ablation:
        # The solvers' versions do not matter here.
        tc = toolchain([])[:4]
        print("\n".join(tc), file=sys.stderr)
        ablation(rows, args, tc)
        return
    tc = toolchain(solvers)
    print("\n".join(tc), file=sys.stderr)
    results = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        futures = {pool.submit(evaluate, row, args, solvers): row for row in rows}
        for fut in concurrent.futures.as_completed(futures):
            r = fut.result()
            results.append(r)
            print("%-40s %-16s %s" % (r["program"], r.get("invargent", ""),
                                      " ".join("%s=%s" % (s, r.get(s, "-")) for s in solvers)
                                      + ("  any: " + " ".join(r.get("any_" + s, "-") for s in solvers)
                                         if args.entry == "any" else "")),
                  file=sys.stderr)
    dsolve = dsolve_table()
    lh = liquidhaskell_table()
    for r in results:
        if r["program"] in dsolve:
            r["dsolve_annotation_lines"] = dsolve[r["program"]]["dsolve_lines"]
        if r["program"] in lh and lh[r["program"]]["verdict"] == "SAFE" \
                and lh[r["program"]]["checked"]:
            r["liquidhaskell_annotation_lines"] = lh[r["program"]]["lines"]
    order = {row[0]: i for i, row in enumerate(rows)}
    results.sort(key=lambda r: order[r["program"]])
    os.makedirs(args.out, exist_ok=True)
    if args.entry == "any":
        write_entry_any(results, solvers, tc, args)
        return
    cols = COLUMNS + [c for s in solvers for c in (s, s + "_time", s + "_model")] \
        + ["flags", "note", "detail"] + METRIC_COLUMNS
    with open(os.path.join(args.out, "results.csv"), "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=cols, extrasaction="ignore")
        w.writeheader()
        for r in results:
            w.writerow(r)
    with open(os.path.join(args.out, "results.md"), "w") as f:
        f.write(markdown(results, solvers, tc, args))
    with open(os.path.join(args.out, "toolchain.txt"), "w") as f:
        f.write("\n".join(tc) + "\n")
    print("Wrote %s/results.{csv,md}" % args.out, file=sys.stderr)


if __name__ == "__main__":
    main()

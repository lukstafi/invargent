#!/usr/bin/env python3
"""InvarGenT on the DSolve tier with halving declared as floor division.

The examples declare halving as exact: `div2 : ∀n. Integer (2 n) → Integer n`, which
is true only of even arguments. This script rewrites each such declaration to
a floor-division type and runs InvarGenT on the result, with the flags the
example has in bench/programs.tsv and the checker on. The settings in
bench/auto_settings.tsv replace -auto, under which a refuted exact control
would be tried again.

The source scan is for the checked-in DSolve fixtures. For a migrated row
whose exact-division control `<name>_exact.gadt` exists beside `<name>.gadt`,
the script reads `<name>_exact.gadt` as the exact baseline while keeping the
row's name and flags from `bench/programs.tsv`. It rewrites only
column-one div2/div4 declarations with the exact type spelling below and
counts textual name occurrences outside their declaration prefixes. It does
not parse GADT syntax or distinguish calls from mentions in comments, strings
or shadowed bindings. Edit labels come from the opening `(* floor: ... *)`
comment. Other layouts and declarations are outside the experiment.
For compiler diagnostics it recognizes the exact rejection footer
`To skip this check, use -no_check.` and the `Checker:` line prefix.
Within a report carrying that footer, `ev.undecided_or` classifies
`Checker: [undecided]` as `checker undecided` and `Checker: [refuted]`
(or any untagged rejection) as `checker rejects`. A `Checker:` line
without that footer is recorded as `checker error`. The full diagnostic
remains in the CSV.

Two types are tried for a divisor d:

- existential: `∀n. Integer n → ∃k[d k ≤ n ∧ n ≤ d k + d-1]. Integer k`. The result
  is some `k` in the band, and the caller learns no more. This is what the
  LiquidHaskell ports state (`2 v <= x < 2 v + 2`).
- universal: `∀n, k[d k ≤ n ∧ n ≤ d k + d-1]. Integer n → Integer k`. InvarGenT
  solves for `k` at each call. The checker verifies that the integer witness
  exists in the band.

The variants are generated into a scratch directory (`--emit DIR` keeps a
copy); the examples stay as they are. The hand-edited variants are in
bench/floor/NAME.FORM.EDIT.gadt. Each starts with a comment `(* floor: ... *)`
that says what the edit adds to the generated variant.

Outputs: bench/results/floor_division.md and floor_division.csv.
floor_division.csv records run provenance in leading `# key: value` lines
(`date`, `invargent`, `compiler_sha256`, `profile`, `ocaml`, `z3`, `box`, `machine`,
`limits`) and per-row `flags` and `fixture_sha256` (the SHA-256 of the exact
UTF-8 source passed to InvarGenT for that variant).
bench/floor/NOTES.md describes the original run.
"""
import argparse
import concurrent.futures
import csv
import glob
import hashlib
import os
import re
import shutil
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import evaluate as ev  # noqa: E402

FLOOR = os.path.join(ev.ROOT, "bench", "floor")

# The divisor in the primitive's name must match the coefficient in its type.
# The rewriter only handles column-one, single-line declarations. The guard
# in test_evaluate.py also catches declarations split across lines.
EXACT = re.compile(
    r"^external let (div([24])) : ∀n\. Integer \(\2 n\) → Integer n(?= = )", re.M)

FORMS = {
    "existential": lambda f, d: "external let %s : ∀n. Integer n → ∃k[%d k ≤ n ∧ n ≤ %d k + %d]. Integer k"
    % (f, d, d, d - 1),
    "universal": lambda f, d: "external let %s : ∀n, k[%d k ≤ n ∧ n ≤ %d k + %d]. Integer n → Integer k"
    % (f, d, d, d - 1),
}

EDIT = re.compile(r"\A\(\* floor: (.*?) \*\)\n")


def baseline_source_path(name, examples_dir=None):
    """Return the exact-division control when present, otherwise the fixture."""
    if examples_dir is None:
        examples_dir = ev.EXAMPLES
    exact = os.path.join(examples_dir, name + "_exact.gadt")
    if os.path.exists(exact):
        return exact
    return os.path.join(examples_dir, name + ".gadt")


def variant(source, form):
    return EXACT.sub(lambda m: FORMS[form](m.group(1), int(m.group(2))), source)


def calls(source):
    """Count references to the primitives in the fixture."""
    names = set(m.group(1) for m in EXACT.finditer(source))
    body = EXACT.sub("", source)
    return sum(len(re.findall(r"\b%s\b" % n, body)) for n in names)


def signature(gadti):
    """The schemes of the program's own definitions, one per item."""
    items = re.split(r"\n\s*\n", gadti)
    return [ev.normalize(i) for i in items if i.lstrip().startswith("val ")]


def message(out):
    """The tool's message without the advice that follows it."""
    lines = [l.strip() for l in out.strip().splitlines() if l.strip()]
    lines = [l for l in lines if not l.startswith(
        ("To allow unreachable", "Perhaps increase", "To skip this check"))]
    return " ".join(lines)


def run_one(name, flags, source, limit, check_timeout=ev.DEFAULT_CHECK_TIMEOUT_MS):
    work = tempfile.mkdtemp(prefix="invargent-floor-")
    try:
        data = source.encode("utf-8")
        with open(os.path.join(work, name + ".gadt"), "wb") as f:
            f.write(data)
        status, out, secs = ev.run(
            ev.checked_invargent_cmd(
                ev.EXE, [], flags, name + ".gadt",
                argparse.Namespace(check_timeout=check_timeout),
            ),
            limit, cwd=work)
        res = {
            "time": "%.2f" % secs,
            "annotations": ev.annotations(source),
            "fixture_sha256": hashlib.sha256(data).hexdigest(),
        }
        if status is None:
            res["outcome"] = "timeout"
        elif status < 0:
            res["outcome"] = "killed"
            res["message"] = "signal %d" % -status
        elif status != 0:
            lines = out.splitlines()
            if "To skip this check, use -no_check." in lines:
                if ev.undecided_or(status, out) == "undecided":
                    res["outcome"] = "checker undecided"
                else:
                    res["outcome"] = "checker rejects"
            elif any(line.startswith("Checker:") for line in lines):
                res["outcome"] = "checker error"
            else:
                res["outcome"] = "rejects"
            res["message"] = message(out)
        else:
            res["outcome"] = "accepts"
            res["signature"] = signature(
                ev.read_text(os.path.join(work, name + ".gadti")))
        return res
    finally:
        shutil.rmtree(work, ignore_errors=True)


def edits(name, form):
    """The hand-edited variants of a program, fewest additions first."""
    found = []
    for path in glob.glob(os.path.join(FLOOR, "%s.%s.*.gadt" % (name, form))):
        source = ev.read_text(path)
        m = EDIT.match(source)
        found.append((m.group(1) if m else "edited", os.path.basename(path), source))
    return sorted(found, key=lambda e: (e[0].count(","), e[1]))


def same(res, original):
    return res.get("signature") is not None and res["signature"] == original.get("signature")


def original_types(res, original):
    if original["outcome"] != "accepts":
        return "unavailable"
    return "yes" if same(res, original) else "no"


def matching_edit(r, form):
    return next((e for e in r["edits"][form] if same(e, r["original"])), None)


def outcome_cell(res, original):
    if res["outcome"] == "accepts" and not same(res, original):
        if original["outcome"] != "accepts":
            return "accepts, baseline unavailable"
        return "accepts, other types"
    return res["outcome"]


class _RawCell(str):
    """A table cell whose inline Markdown is already escaped for table layout."""


def sig_cell(res, original=None):
    if res["outcome"] != "accepts":
        return ""
    if original is not None and same(res, original):
        return "same"
    # GFM code spans treat backslashes literally, while table cell splitting
    # still unescapes `\|` to `|`.
    return _RawCell(
        "<br>".join("`%s`" % v.replace("|", "\\|") for v in res["signature"])
    )


def needed(r, form):
    """The smallest edit under which the program gets its original types."""
    if r["original"]["outcome"] != "accepts":
        return "baseline unavailable"
    if same(r[form], r["original"]):
        return "nothing"
    edit = matching_edit(r, form)
    if edit is not None:
        return edit["edit"]
    return "no matching edit" if r["edits"][form] else "no matching signature"


def row(cells):
    return "| " + " | ".join(
        c if isinstance(c, _RawCell) else ev.markdown_cell(c) for c in cells
    ) + " |"


def table(names, results, with_needed):
    head = ["program", "original", "signature", "(s)"]
    for form in FORMS:
        head += [form, "signature", "(s)"] + (["needs"] if with_needed else [])
    out = [row(head), "|" + "---|" * len(head)]
    for name in names:
        r = results[name]
        o = r["original"]
        if not r["primitives"]:
            cells = [name, o["outcome"], "", o["time"]]
            need = "nothing" if o["outcome"] == "accepts" else "baseline unavailable"
            for form in FORMS:
                cells += ["no division primitive", "", ""] + ([need] if with_needed else [])
            out.append(row(cells))
            continue
        cells = [name, o["outcome"], sig_cell(o), o["time"]]
        for form in FORMS:
            x = r[form]
            cells += [outcome_cell(x, o) if r["calls"] else x["outcome"] + ", never calls it",
                      sig_cell(x, o), x["time"]]
            if with_needed:
                cells.append(needed(r, form))
        out.append(row(cells))
    return out


def short(msg, limit=420):
    n = msg.count("does not follow")
    if len(msg) > limit:
        msg = msg[:limit].rstrip() + " …"
        if n > 1:
            msg += " (%d obligations in all)" % n
    return msg


def markdown(results, whole, tc, args):
    rest = [n for n in results if n not in whole]
    using = [n for n in whole if results[n]["primitives"]]
    unchanged = [n for n in whole if not results[n]["primitives"]]
    accepted_unchanged = [n for n in unchanged
                          if results[n]["original"]["outcome"] == "accepts"]
    out = ["# The DSolve tier with halving as floor division", "",
           "Generated by `bench/floor_division.py`. Toolchain and machine:", ""]
    out += ["- " + l for l in tc]
    out += ["- " + ev.limits_line(args, include_chc=False), ""]
    out += ["The examples declare `div2 : ∀n. Integer (2 n) → Integer n` and "
            "`div4 : ∀n. Integer (4 n) → Integer n`, which are true only of arguments the "
            "divisor divides. Each generated variant replaces these declarations and "
            "nothing else, and runs with the flags its example has in `programs.tsv`. "
            "Two floor-division types are tried.", "",
            "- existential: `div2 : ∀n. Integer n → ∃k[2 k ≤ n ∧ n ≤ 2 k + 1]. Integer k`, and "
            "`4 k ≤ n ∧ n ≤ 4 k + 3` for `div4`. The caller learns only that the "
            "result is in the band. On integers these bounds are equivalent to "
            "the LiquidHaskell bounds (`2 v <= x < 2 v + 2`).",
            "- universal: `div2 : ∀n, k[2 k ≤ n ∧ n ≤ 2 k + 1]. Integer n → Integer k`. "
            "InvarGenT solves for `k` at each call. Over the integers the band holds "
            "one `k`. The search uses rational arithmetic to propose the answer. "
            "The checker verifies that the integer witness exists.", ""]
    out += ["## Summary", ""]
    comparable = [n for n in using if results[n]["original"]["outcome"] == "accepts"]
    unavailable = [n for n in using if n not in comparable]
    if unavailable:
        out += ["The exact-division baseline has no checked signature for %s."
                % ", ".join(unavailable), ""]
    for form in FORMS:
        plain = [n for n in comparable if same(results[n][form], results[n]["original"])]
        got = {}
        for n in comparable:
            if n not in plain:
                edit = matching_edit(results[n], form)
                if edit is not None:
                    got[n] = edit
        kept = ([results[n]["original"] for n in accepted_unchanged]
                + [results[n][form] for n in plain] + list(got.values()))
        no_annot = sum(r["annotations"] == 0 for r in kept)
        lost = [n for n in comparable if n not in plain and n not in got]
        accepted = [n for n in using if any(
            trial["outcome"] == "accepts"
            for trial in [results[n][form]] + results[n]["edits"][form])]
        s = ("- %s. %d of %d programs without a division primitive passed their "
             "baseline run. Of the %d with a division primitive, %d checked in a "
             "generated or edited variant."
             % (form, len(accepted_unchanged), len(unchanged), len(using), len(accepted)))
        if comparable:
            s += (" Of the %d with a checked baseline, %d kept their original types "
                  "as generated%s." % (len(comparable), len(plain),
                                        (" (%s)" % ", ".join(plain)) if plain else ""))
        for n, e in got.items():
            s += " %s gets its original types after an edit (%s)." % (n, e["edit"])
        if lost:
            s += " No run matched the baseline signature for %s." % ", ".join(lost)
        s += (" %d of %d whole programs are accepted with their original types and no "
              "type annotations." % (no_annot, len(whole)))
        out.append(s)
    for form in FORMS:
        calling = [n for n in results if results[n]["calls"]]
        ok = [n for n in calling if results[n][form]["outcome"] == "accepts"]
        keep = [n for n in ok if same(results[n][form], results[n]["original"])]
        base = [n for n in calling if results[n]["original"]["outcome"] == "accepts"]
        out.append("- %s, over the %d programs of the tier that call a division "
                   "primitive: generated variants accepted, %d; with the original "
                   "types, %d; originals accepted, %d."
                   % (form, len(calling), len(ok), len(keep), len(base)))
    out += ["", "## Whole programs", "",
            "`same` means the signature of the original. `needs` is the smallest edit "
            "of `bench/floor` under which the program gets its original types. Times "
            "are wall-clock seconds for inference with the checker.", ""]
    out += table(whole, results, True)
    out += ["", "## Edited variants", "",
            "The files of `bench/floor`. `adds` is what the file has that the "
            "generated variant lacks.", ""]
    head = ["file", "adds", "outcome", "signature", "(s)"]
    out += [row(head), "|" + "---|" * len(head)]
    for name in results:
        for form in FORMS:
            for e in results[name]["edits"][form]:
                out.append(row([e["file"], e["edit"],
                                outcome_cell(e, results[name]["original"]),
                                sig_cell(e, results[name]["original"]), e["time"]]))
    out += ["", "## The other programs of the tier that declare a division primitive", ""]
    out += table(rest, results, False)
    out += ["", "## Messages", "",
            "Details for floor-division runs without a checked signature.", ""]
    for name in results:
        r = results[name]
        for form in FORMS:
            if not r["primitives"]:
                continue
            for label, x in [(form, r[form])] + [(e["file"], e) for e in r["edits"][form]]:
                if x["outcome"] == "accepts":
                    continue
                msg = x.get("message") or "no answer within %d s" % args.infer_timeout
                out.append("- `%s`, %s: %s" % (name, label, short(msg)))
    return "\n".join(out) + "\n"


def find_output_collisions(output_paths, runnable, *, examples_dir=None, floor_dir=None):
    """Return `(out_path, reason)` for the first output aliasing an input or protected tree."""
    if examples_dir is None:
        examples_dir = ev.EXAMPLES
    if floor_dir is None:
        floor_dir = FLOOR
    inputs = [
        os.path.join(ev.ROOT, "bench", "programs.tsv"),
        os.path.join(ev.ROOT, "bench", "auto_settings.tsv"),
        os.path.join(ev.ROOT, "bench", "dsolve.tsv"),
        os.path.join(ev.ROOT, "dune"),
        os.path.join(ev.ROOT, "dune-project"),
        ev.EXE,
        os.path.abspath(__file__),
        os.path.abspath(ev.__file__),
    ]
    for name, _flags, _source, prims in runnable:
        inputs.append(baseline_source_path(name, examples_dir=examples_dir))
        if prims:
            for form in FORMS:
                inputs.extend(
                    glob.glob(os.path.join(floor_dir, "%s.%s.*.gadt" % (name, form)))
                )
    protected_dirs = (examples_dir, floor_dir, os.path.join(ev.ROOT, "src"))
    return ev.find_any_output_collision(
        output_paths, inputs=inputs, protected_dirs=protected_dirs,
    )


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("programs", nargs="*", help="only these programs")
    ap.add_argument("--jobs", type=int, default=4,
                    help="programs run in parallel (default 4)")
    ap.add_argument("--infer-timeout", type=ev.whole_time_limit, default=180,
                    help="seconds for one InvarGenT run (default 180)")
    ap.add_argument("--check-timeout", type=int, default=ev.DEFAULT_CHECK_TIMEOUT_MS,
                    metavar="MS",
                    help="value in ms passed to the compiler's -check_timeout "
                    "(default %d; 0 uses the resource limit alone)"
                    % ev.DEFAULT_CHECK_TIMEOUT_MS)
    ap.add_argument("--out", default=os.path.join(ev.ROOT, "bench", "results"))
    ap.add_argument("--no-build", action="store_true",
                    help="run the release compiler already built, and record its "
                    "revision as not verified")
    ap.add_argument("--emit", help="also write the generated variants to this directory")
    args = ap.parse_args()
    if args.check_timeout < 0:
        ap.error("--check-timeout must be non-negative")
    all_rows = ev.one_search(ev.load_programs())
    try:
        selected = ev.select_programs(all_rows, args.programs, ["dsolve"])
    except ValueError as e:
        ap.error(str(e))
    selected_names = {row[0] for row in selected}
    whole = [n for n in ev.dsolve_table()
             if not args.programs or n in args.programs]
    rows = [(name, flags.split())
            for name, _tier, flags, _tags, _note in selected]
    # The whole programs first, then the tier's other programs.
    rows.sort(key=lambda r: whole.index(r[0]) if r[0] in whole else len(whole))
    runnable = []
    for name, flags in rows:
        source = ev.read_text(baseline_source_path(name))
        prims = sorted(set(m.group(1) for m in EXACT.finditer(source)))
        if not prims and name not in whole:
            continue
        runnable.append((name, flags, source, prims))
    if args.programs:
        runnable_names = {item[0] for item in runnable}
        tier_by_name = {row[0]: row[1] for row in all_rows}
        dropped = []
        for name in dict.fromkeys(args.programs):
            if name not in selected_names:
                dropped.append(
                    "%r (tier %r, not 'dsolve')" % (name, tier_by_name[name])
                )
            elif name not in runnable_names:
                dropped.append(
                    "%r (not a whole DSolve program and declares no exact div2/div4)"
                    % name
                )
        if dropped:
            ap.error("floor_division.py cannot run selected program(s): %s"
                     % "; ".join(dropped))
    elif not runnable:
        ap.error("dsolve tier has no whole DSolve program or exact div2/div4 declaration")
    report_outputs = ev.output_artifact_paths(
        args.out, ("floor_division.csv", "floor_division.md"),
    )
    emit_outputs = tuple(
        os.path.join(args.emit, "%s.%s.gadt" % (name, form))
        for name, _flags, _source, prims in runnable
        if prims
        for form in FORMS
    ) if args.emit else ()
    all_outputs = report_outputs + emit_outputs
    collision = find_output_collisions(all_outputs, runnable)
    if collision is not None:
        out_path, reason = collision
        ap.error(f"output path {out_path} aliases input or protected directory {reason}")
    if shutil.which("z3") is None:
        ap.error("z3 is required for the InvarGenT checker")
    ev.prepare_compiler(build=not args.no_build)
    tc = ev.toolchain(exclude_paths=all_outputs, built=not args.no_build)
    print("\n".join(tc), file=sys.stderr)
    results = {}
    jobs = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        def submit(name, key, flags, text):
            jobs.append((name, key, pool.submit(
                run_one, name, flags, text, args.infer_timeout, args.check_timeout)))
        for name, flags, source, prims in runnable:
            results[name] = {"flags": " ".join(flags), "primitives": prims,
                             "calls": calls(source),
                             "edits": {form: [] for form in FORMS}}
            submit(name, ("original",), flags, source)
            if not prims:
                continue
            for form in FORMS:
                text = variant(source, form)
                if args.emit:
                    os.makedirs(args.emit, exist_ok=True)
                    path = os.path.join(args.emit, "%s.%s.gadt" % (name, form))
                    with open(path, "w", encoding="utf-8") as f:
                        f.write(text)
                submit(name, (form,), flags, text)
                for edit, file, text in edits(name, form):
                    submit(name, (form, edit, file), flags, text)
        for name, key, fut in jobs:
            res = fut.result()
            if len(key) == 1:
                results[name][key[0]] = res
            else:
                res.update({"edit": key[1], "file": key[2]})
                results[name]["edits"][key[0]].append(res)
            print("%-34s %-44s %-16s %6s" % (
                name, key[-1], res["outcome"], res["time"]), file=sys.stderr)
    os.makedirs(args.out, exist_ok=True)
    limit_line = ev.limits_line(args, include_chc=False)
    with open(os.path.join(args.out, "floor_division.csv"), "w", encoding="utf-8", newline="") as f:
        for l in tc + [limit_line]:
            f.write("# " + l + "\n")
        w = csv.writer(f)
        w.writerow(["program", "flags", "fixture_sha256", "variant", "adds",
                    "outcome", "time", "annotations", "original_types",
                    "signature", "message"])
        for name, r in results.items():
            runs = [("original", "", r["original"])]
            for form in FORMS:
                if form in r:
                    runs.append((form, "", r[form]))
                runs += [(e["file"], e["edit"], e) for e in r["edits"][form]]
            for label, adds, x in runs:
                w.writerow([name, r["flags"], x["fixture_sha256"], label, adds,
                            x["outcome"], x["time"], x["annotations"],
                            original_types(x, r["original"]),
                            " ".join(x.get("signature", [])), x.get("message", "")])
    with open(os.path.join(args.out, "floor_division.md"), "w", encoding="utf-8") as f:
        f.write(markdown(results, whole, tc, args))
    print("Wrote %s/floor_division.{csv,md}" % args.out, file=sys.stderr)


if __name__ == "__main__":
    main()

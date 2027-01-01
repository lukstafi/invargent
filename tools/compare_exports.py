#!/usr/bin/env python3
"""Compare the OCaml that two commits export for the programs of `examples/`.

    python3 -B tools/compare_exports.py BASE NEW DIR [--only NAME... | --slice K/N]
                                        [--ocamlc | --texts SEED/COUNT [--generator FILE]]
                                        [--jobs N] [--timeout S] [--reuse OLD]
                                        [--merge COMMIT] [--drop-builds]

BASE and NEW are commits of this repository. The tool builds each from `git
archive`, so no uncommitted change can enter, and gives both compilers the same
programs: every `examples/*.gadt` of NEW. The names of these files may have ASCII
letters, digits, `_`, `-` and `.` only, since the tool prints them and writes them
into a table. Any other name is an error before a compiler runs, also when the
options leave that file out. The tool exports each program twice, as written and
with `-full_annot`. It prints each export that BASE writes and that NEW does not
(LOST) or writes with another text (CHANGED).

Many programs need options, such as `-same_with_assertions`. The tool takes them
from NEW's `src/FixtureRegistry.ml` and `bench/programs.tsv`, as the listing of
NEW's `src/CheckProgramFlags.exe` gives them. A program that the listing lacks
runs without options. The tool drops a listed `-full_annot`, since every program
runs at both levels. An option that one of the compilers rejects is an error.

Both compilers run with `-no_check`, so the tool says nothing about the checker.
Without `--ocamlc` they also run with `-no_verif`, and nothing compiles the
exports. When `ocamlc` rejects an export, the compiler writes it again with its
functions annotated. The tool does not make that text then, but `-full_annot`
prints the same annotations and those of local definitions.

With `--ocamlc`, each compiler compiles its export, and writes and compiles a
second text when `ocamlc` rejects the first, and sometimes a third. It also writes
another text when OCaml gives a value of the first a less general type than the
interface does, and that text then counts as the next attempt. The tool compares
only the last text, so a change in a text that both sides give up goes
unseen without `--texts`. An export that `ocamlc` never accepts counts as refused. DIR/attempts.tsv
then has a row for every export, with the attempt that `ocamlc` accepts on each
side, or why there is none. Below the counts, the tool prints how many exports each
attempt accepts, up to 20 names of those that need more than one, and those whose
attempt differs between the sides. Such a difference alone does not change the exit
status. The file and the summary also come when BASE refuses every program.
`--reuse` takes no answer from a run without the option.

With `--texts SEED/COUNT`, the tool compares every text that the compiler would try
for an export, also those after the first that `ocamlc` accepts. Hardly any example
needs the later ones, so the tool adds COUNT generated programs, with the option
`-allow_dead_code`. They come from `tools/generators/tuples.py` or from `--generator
FILE`, as `tools/compare_generated.py` describes. Both compilers write their texts
with `-ml_texts`, so both commits need that option. Each text has a name there, and
the tool compares those with the same name. It prints one difference for equal texts
of an export and joins their names: `slide3/as_written/binding+naming`. A name that
NEW lacks is a loss. One that BASE lacks is not compared, and a line says so. The
tool then gives each different text to `ocamlc`. It prints each export of NEW for
which `ocamlc` accepts an earlier text and rejects a later one (REJECTED), unless it
does so for the text of that name in BASE too, or BASE is undecided about it. All
such exports are named below the counts, where the exit status ignores those of both
sides. A later text can be right and fail: it states the type of the interface, and
OCaml can give the value a narrower one. The tool does not say so when a text is
less general than the interface, or when its compiled program behaves differently. A
text that the compiler refuses to write is not a rejected one, but counts as lost if
BASE writes it. DIR/texts.tsv has a row for every text, and DIR/texts/N the N-th
text with the output of `ocamlc`.

An export that reaches the time limit, 600 s by default, or whose compiler a
signal kills, is undecided. It shows neither agreement nor loss. The tool lists
it unless BASE refuses the program, because then nothing can be lost. Below the
counts, it names every undecided export by the side that is undecided. To decide
one, repeat the command in a new DIR with `--reuse` and a longer `--timeout`, and
with `--jobs 1` if the box was busy. A text for which `ocamlc` reaches the limit is
undecided too. `--reuse` keeps no answer of `--texts` about what `ocamlc` accepts.

`--only NAME` compares only the program `examples/NAME.gadt`. The option can be
repeated. `--slice K/N` compares every N-th program from the K-th, in the order of
their names, so the N slices cover the programs of NEW without overlap. It cannot
be combined with `--only`. The slices of `--texts` divide the generated programs too,
and `--only` keeps them all. `--reuse OLD`, `--merge COMMIT`, `--drop-builds`, DIR and what the tool needs on `PATH` are
as in `tools/compare_generated.py`, whose header describes them.

Exit codes:
  0  NEW writes the same text for every export of BASE
  1  an export is lost or has another text, or `--texts` finds a rejected text that
     BASE does not have
  2  usage error, a slice without programs, a file name that the tool does not
     take, a build that fails, or programs that show nothing because BASE refuses
     them all
  3  no export is lost or changed, but some are undecided
"""

from collections import defaultdict
from functools import partial
import json
from pathlib import Path
import re
import subprocess
import sys

import compare_generated as programs
import compare_hole_sweeps as sweeps
from diff_hole_reports import RAW, ToolError

sys.path.insert(0, str(sweeps.ROOT / "bench"))
from evaluate import parse_slice  # noqa: E402
from parity_tally import parse_fixture_listing  # noqa: E402

NAME = re.compile(r"[A-Za-z0-9_.-]+")
LEVELS = {"as_written": (), "full_annot": ("-full_annot",)}
GENERATOR = programs.GENERATOR.with_name("tuples.py")
TEXTS = "p.texts"
ACCEPTED, REJECTED = "accepted", "rejected"
UNKNOWN = object()  # Not the name of a text.
WHERE = NEW_ALONE, BOTH, BASE_ALONE, UNDECIDED_BASE, UNDECIDED_NEW = (
    "in the new commit alone", "on both sides", "in the base alone",
    "in the new commit, with an undecided base", "in the base, with an undecided new commit")


def fixture_options(tree):
    """The options of each program that the suite or the manifest names, without
    `-full_annot`."""
    listing = subprocess.run(
        [sweeps.executable(tree, "CheckProgramFlags"), "--list", "src/FixtureRegistry.ml",
         "bench/programs.tsv"], cwd=tree, env=sweeps.environment(), capture_output=True, text=True)
    if listing.returncode != 0:
        raise ToolError(f"{tree} does not list its options: {listing.stderr.strip()}")
    return {row["program"]: tuple(option for option in row["flags"].split()
                                  if option != "-full_annot")
            for row in parse_fixture_listing(listing.stdout)}


def at_both_levels(name, source, options):
    return [programs.Case(f"{name}/{level}", source, (*options, *extra))
            for level, extra in LEVELS.items()]


def examples(tree, only, part, always):
    """Each program of `tree` that `only` or the slice `part` selects, at both
    annotation levels, with its options and those of `always`."""
    paths = {path.stem: path for path in sorted((tree / "examples").glob("*.gadt"))}
    for name in paths:
        if not NAME.fullmatch(name):
            raise ToolError("the new commit has an example with an unsupported name: "
                            + ascii(name + ".gadt"))
    options = fixture_options(tree)
    # A listed program that no example matches would lose its options silently.
    missing = sorted((set(only) | options.keys()) - paths.keys())
    if missing:
        raise ToolError(f"the new commit has no examples/{missing[0]}.gadt")
    first, step = part
    selected = [name for name in sorted(paths) if not only or name in only][first - 1::step]
    return [case for name in selected
            for case in at_both_levels(name, paths[name].read_bytes().decode(**RAW),
                                       (*always, *options.get(name, ())))]


def read_texts(case, result):
    """The texts of one export by name, in the order in which the compiler tries them."""
    texts = {}
    for entry in json.loads(result.text):
        if entry["name"] in texts:
            raise ToolError(f"{case.name} has two texts with the name {entry['name']}")
        texts[entry["name"]] = (programs.Result(programs.ANSWER, entry["text"]) if "text" in entry
                                else programs.Result(programs.REFUSED, entry["refused"]))
    return texts


def export_result(result, texts):
    """What the compiler did with the export as a whole. With `-no_ml`, it also succeeds
    when it refuses every text, and then there is no export."""
    if result.kind == programs.ANSWER and all(text.kind == programs.REFUSED for text in texts.values()):
        return programs.Result(programs.REFUSED, "every text is refused")
    return result


def compile_texts(texts, directory, args):
    """What `ocamlc` says about each of the `texts`, by text: the verdict and the
    directory of that text."""
    commands = programs.Commands()
    directory.mkdir()

    def verdict(numbered):
        number, text = numbered
        place = directory / str(number)
        place.mkdir()
        (place / "p.ml").write_bytes(text.encode(**RAW))
        status = commands.run(["ocamlc", "-w", "-a", "-color", "never", "-c", "p.ml"],
                              place / "log", place, args.timeout)
        if status is None:
            return f"no answer in {args.timeout:g} s", place
        # Any other status says nothing about the text.
        return {0: ACCEPTED, 2: REJECTED}.get(status, f"ocamlc ends with status {status}"), place

    return dict(zip(texts, commands.in_parallel(args.jobs, verdict, enumerate(texts, 1))))


def faults(result, texts, compiled):
    """Whether `ocamlc` rejects a text although it accepts an earlier one, by the name of
    the text: the name of that earlier one, or None without such a fault, or UNKNOWN. A
    name without a text has no fault. The compiler tries equal texts once, so a text is as
    early as the first that it repeats."""
    if result.kind == programs.UNDECIDED:
        return defaultdict(lambda: UNKNOWN)
    accepted, unknown, found = None, False, {}
    for name, text in texts.items():
        if text.kind != programs.ANSWER or text.text in found:
            continue
        verdict = compiled[text.text][0]
        if verdict == ACCEPTED:
            accepted = accepted or name
            found[text.text] = None
        elif verdict == REJECTED:
            found[text.text] = accepted or (UNKNOWN if unknown else None)
        else:
            # It matters only after a text that `ocamlc` accepts, or may accept.
            found[text.text] = UNKNOWN if accepted or unknown else None
            unknown = True
    return defaultdict(lambda: None, {name: found[text.text] for name, text in texts.items()
                                      if text.kind == programs.ANSWER})


def compared_faults(before, after):
    """Which commits have a fault, or None when neither is known to have it."""
    if UNKNOWN in (before, after):
        return (UNDECIDED_BASE if after not in (None, UNKNOWN) else
                UNDECIDED_NEW if before not in (None, UNKNOWN) else None)
    if after:
        return BOTH if before else NEW_ALONE
    return BASE_ALONE if before else None


def grouped(names, key):
    """The `names` in lists with equal keys."""
    groups = {}
    for name in names:
        groups.setdefault(key(name), []).append(name)
    return groups.values()


def print_rejected(case, texts, found, compiled):
    for names in grouped(found, lambda name: texts[name].text):
        _, place = compiled[texts[names[0]].text]
        print(f"-- REJECTED {case.name}/{'+'.join(names)}: {' '.join(case.options)}")
        print(f"   ocamlc accepts the earlier text {found[names[0]]} and rejects this one, {place}/p.ml:")
        programs.print_lines((place / "log").read_text(encoding="utf-8", errors="replace").splitlines())


def write_texts(path, cases, sides, compiled):
    def outcome(text):
        if text is None:
            return "none"
        if text.kind != programs.ANSWER:
            return f"{text.kind}: {programs.printable(text.text)}".replace("\t", " ")
        verdict, place = compiled[text.text]
        return f"{verdict}, {place.name}"

    with open(path, "x", encoding="utf-8") as out:
        print("export", "text", "base", "new", sep="\t", file=out)
        for case, *both in zip(cases, *sides):
            for name in dict.fromkeys(name for texts in both for name in texts):
                print(case.name, name, *(outcome(texts.get(name)) for texts in both), sep="\t", file=out)


def print_coverage(side, exports, compiled):
    """For each text, how many exports have one that differs from all that come before
    it, since an export where it only repeats them shows nothing about it."""
    counts = {}
    for texts in exports:
        earlier = set()
        for name, text in texts.items():
            new, accepted = counts.get(name, (0, 0))
            if text.kind == programs.ANSWER and text.text not in earlier:
                earlier.add(text.text)
                new, accepted = new + 1, accepted + (compiled[text.text][0] == ACCEPTED)
            counts[name] = new, accepted
    print(f"{side}: exports where a text differs from all the earlier ones (and ocamlc accepts it): "
          + ", ".join(f"{name} {new} ({accepted})" for name, (new, accepted) in counts.items()))


def compare_texts(args, cases, base, new, noun, show_source):
    """Compare the texts of each export by name, and give them to `ocamlc`. Return the
    exit status."""
    sides = [[read_texts(case, result) if result.kind == programs.ANSWER else {}
              for case, result in zip(cases, results)] for results in (base, new)]
    compiled = compile_texts(list(dict.fromkeys(
        text.text for side in sides for texts in side for text in texts.values()
        if text.kind == programs.ANSWER)), args.dir / "texts", args)
    write_texts(args.dir / "texts.tsv", cases, sides, compiled)
    rows, missing, added = [], {}, {}
    for case, before, after, old, later in zip(cases, base, new, *sides):
        if not (old and later):
            # One side has no texts, so the export has one row, for what happened to it.
            rows.append((case, export_result(before, old), export_result(after, later)))
            continue
        missing.update(dict.fromkeys(old.keys() - later.keys()))
        added.update(dict.fromkeys(later.keys() - old.keys()))
        for names in grouped([name for name in later if name in old], lambda name: (old[name], later[name])):
            rows.append((case._replace(name=f"{case.name}/{'+'.join(names)}"),
                         old[names[0]], later[names[0]]))
    if not rows:
        raise ToolError("no text has the same name on both sides")
    reported = {where: [] for where in WHERE}
    for case, before, after, old, later in zip(cases, base, new, *sides):
        was, now = faults(before, old, compiled), faults(after, later, compiled)
        names = {where: [] for where in WHERE}
        for name in dict.fromkeys([*later, *old]):
            if where := compared_faults(was[name], now[name]):
                names[where].append(name)
        print_rejected(case, later, {name: now[name] for name in names[NEW_ALONE]}, compiled)
        for where in WHERE:
            if names[where]:
                reported[where].append(f"{case.name}/{'+'.join(names[where])}")
    status = programs.compare(*map(list, zip(*rows)), noun, show_source, counted="texts")
    for side, exports in zip(("base", "new"), sides):
        print_coverage(side, exports, compiled)
    for where, names in reported.items():
        # All of them, since no other line says which these are.
        print(f"{len(names)} exports with a later text that ocamlc rejects after an earlier one that it "
              f"accepts, {where}" + (f": {', '.join(names)}" if names else ""))
    if added:
        print(f"Not compared, because the base has no text of that name: {', '.join(sorted(added))}")
    if missing:
        print(f"LOST: the new commit has no text of the name {', '.join(sorted(missing))}")
    stopped = [(verdict, place) for verdict, place in compiled.values() if verdict not in (ACCEPTED, REJECTED)]
    for verdict, place in stopped:
        print(f"undecided text {place}/p.ml: {verdict}")
    print(f"{args.dir / 'texts.tsv'} has every text of every export")
    if missing or reported[NEW_ALONE]:
        return 1
    return status or (3 if stopped else 0)


def run(args):
    generated = []
    always = ("-no_check",) if args.ocamlc else ("-no_check", "-no_verif")
    if args.texts:
        # Without the export itself, a program of which every text is refused still has them.
        always = ("-no_check", "-no_ml", "-ml_texts", TEXTS)
        first, step = args.slice
        drawn = programs.draw(args.generator or GENERATOR, [args.texts])[first - 1::step]
        generated = [case for program in drawn
                     for case in at_both_levels(program.name, program.source,
                                                (*always, "-allow_dead_code"))]
    commits = sweeps.two_commits(args.base, args.new, args.merge)
    sys.stdout.flush()
    sweeps.new_directory(args)
    base, new = trees = sweeps.tree_paths(args.dir, commits)
    sweeps.build(commits[0], base, "Main", checker=False)
    sweeps.build(commits[1], new, "Main", "CheckProgramFlags", checker=False)
    cases = examples(new, args.only, args.slice, always) + generated
    if not cases:
        raise ToolError(f"slice {'/'.join(map(str, args.slice))} selects no programs")
    dropped = ({path.stem for path in (base / "examples").glob("*.gadt")}
               - {path.stem for path in (new / "examples").glob("*.gadt")})
    if dropped:
        print(f"Not compared, because the new commit lacks them: {', '.join(sorted(dropped))}")
    if args.texts:
        return programs.compare_sides(cases, trees, TEXTS, "text", args,
                                      comparison=partial(compare_texts, args))
    return programs.compare_sides(cases, trees, "p.ml", "export", args, attempts=args.ocamlc)


def main(argv=None):
    parser = programs.arguments(__doc__)
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument("--only", action="append", default=[], metavar="NAME",
                           help="compare only examples/NAME.gadt (repeatable)")
    selection.add_argument("--slice", type=parse_slice, default=(1, 1), metavar="K/N",
                           help="compare the K-th of N slices that together cover the programs")
    compilation = parser.add_mutually_exclusive_group()
    compilation.add_argument("--ocamlc", action="store_true",
                             help="also compile the exports, and report which attempt ocamlc accepts")
    compilation.add_argument("--texts", type=sweeps.seed_and_count, metavar="SEED/COUNT",
                             help="compare every text that an export can have, also for generated programs")
    parser.add_argument("--generator", type=Path, metavar="FILE",
                        help="with --texts, a Python file whose `program(rnd)` returns a program")
    # The slowest programs take minutes on a busy box.
    parser.set_defaults(timeout=600)
    args = parser.parse_args(argv)
    if args.generator and not args.texts:
        parser.error("--generator needs --texts")
    return programs.finish("compare_exports", run, args)


if __name__ == "__main__":
    programs.unwind_on_sigterm()
    sys.exit(main())

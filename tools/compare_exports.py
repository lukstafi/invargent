#!/usr/bin/env python3
"""Compare the OCaml that two commits export for the programs of `examples/`.

    python3 -B tools/compare_exports.py BASE NEW DIR [--only NAME... | --slice K/N]
                                        [--ocamlc] [--jobs N] [--timeout S] [--reuse OLD]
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
unseen. An export that `ocamlc` never accepts counts as refused. DIR/attempts.tsv
then has a row for every export, with the attempt that `ocamlc` accepts on each
side, or why there is none. Below the counts, the tool prints how many exports each
attempt accepts, up to 20 names of those that need more than one, and those whose
attempt differs between the sides. Such a difference alone does not change the exit
status. The file and the summary also come when BASE refuses every program.
`--reuse` takes no answer from a run without the option.

An export that reaches the time limit, 600 s by default, or whose compiler a
signal kills, is undecided. It shows neither agreement nor loss. The tool lists
it unless BASE refuses the program, because then nothing can be lost. Below the
counts, it names every undecided export by the side that is undecided. To decide
one, repeat the command in a new DIR with `--reuse` and a longer `--timeout`, and
with `--jobs 1` if the box was busy.

`--only NAME` compares only the program `examples/NAME.gadt`. The option can be
repeated. `--slice K/N` compares every N-th program from the K-th, in the order of
their names, so the N slices cover the programs of NEW without overlap. It cannot
be combined with `--only`. `--reuse OLD`, `--merge COMMIT`, `--drop-builds`, DIR and what the tool needs on `PATH` are
as in `tools/compare_generated.py`, whose header describes them.

Exit codes:
  0  NEW writes the same text for every export of BASE
  1  an export is lost or has another text
  2  usage error, a slice without programs, a file name that the tool does not
     take, a build that fails, or programs that show nothing because BASE refuses
     them all
  3  no export is lost or changed, but some are undecided
"""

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


def examples(tree, only, part, ocamlc):
    """Each program of `tree` that `only` or the slice `part` selects, at both
    annotation levels."""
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
    if not selected:
        raise ToolError(f"slice {first}/{step} selects no programs")
    skipped = ("-no_check",) if ocamlc else ("-no_check", "-no_verif")
    return [programs.Case(f"{name}/{level}", paths[name].read_bytes().decode(**RAW),
                          (*skipped, *options.get(name, ()), *extra))
            for name in selected for level, extra in LEVELS.items()]


def run(args):
    commits = sweeps.two_commits(args.base, args.new, args.merge)
    sys.stdout.flush()
    sweeps.new_directory(args)
    base, new = trees = sweeps.tree_paths(args.dir, commits)
    sweeps.build(commits[0], base, "Main", checker=False)
    sweeps.build(commits[1], new, "Main", "CheckProgramFlags", checker=False)
    cases = examples(new, args.only, args.slice, args.ocamlc)
    dropped = ({path.stem for path in (base / "examples").glob("*.gadt")}
               - {path.stem for path in (new / "examples").glob("*.gadt")})
    if dropped:
        print(f"Not compared, because the new commit lacks them: {', '.join(sorted(dropped))}")
    return programs.compare_sides(cases, trees, "p.ml", "export", args, attempts=args.ocamlc)


def main(argv=None):
    parser = programs.arguments(__doc__)
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument("--only", action="append", default=[], metavar="NAME",
                           help="compare only examples/NAME.gadt (repeatable)")
    selection.add_argument("--slice", type=parse_slice, default=(1, 1), metavar="K/N",
                           help="compare the K-th of N slices that together cover the programs")
    parser.add_argument("--ocamlc", action="store_true",
                        help="also compile the exports, and report which attempt ocamlc accepts")
    # The slowest programs take minutes on a busy box.
    parser.set_defaults(timeout=600)
    return programs.finish("compare_exports", run, parser.parse_args(argv))


if __name__ == "__main__":
    programs.unwind_on_sigterm()
    sys.exit(main())

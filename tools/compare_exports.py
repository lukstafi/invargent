#!/usr/bin/env python3
"""Compare the OCaml that two commits export for the programs of `examples/`.

    python3 -B tools/compare_exports.py BASE NEW DIR [--only NAME]... [--jobs N]
                                        [--timeout S] [--reuse OLD]

BASE and NEW are commits of this repository. The tool builds each from `git
archive`, so no uncommitted change can enter, and gives both compilers the same
programs: every `examples/*.gadt` of NEW. It exports each program twice, as
written and with `-full_annot`. It prints each export that BASE writes and that
NEW does not (LOST) or writes with another text (CHANGED).

Many programs need options, such as `-same_with_assertions`. The tool takes them
from NEW's `src/FixtureRegistry.ml` and `bench/programs.tsv`, as the listing of
NEW's `src/CheckProgramFlags.exe` gives them. A program that the listing lacks
runs without options. The tool drops a listed `-full_annot`, since every program
runs at both levels. An option that one of the compilers rejects is an error.

Both compilers run with `-no_check -no_verif`. The tool therefore says nothing
about the checker, and does not compile the exports. When `ocamlc` rejects an
export, the compiler writes it again with its functions annotated. The tool does
not make that text, but `-full_annot` prints the same annotations and those of
local definitions.

An export that reaches the time limit, 600 s by default, or whose compiler a
signal kills, is undecided. It shows neither agreement nor loss. The tool lists
it unless BASE refuses the program, because then nothing can be lost. To decide
it, repeat the command in a new DIR with `--reuse` and a longer `--timeout`, and
with `--jobs 1` if the box was busy.

`--only NAME` compares only the program `examples/NAME.gadt`. The option can be
repeated. `--reuse OLD`, DIR and what the tool needs on `PATH` are as in
`tools/compare_generated.py`, whose header describes them.

Exit codes:
  0  NEW writes the same text for every export of BASE
  1  an export is lost or has another text
  2  usage error, a build that fails, or programs that show nothing because BASE
     refuses them all
  3  no export is lost or changed, but some are undecided
"""

import subprocess
import sys

import compare_generated as programs
import compare_hole_sweeps as sweeps
from diff_hole_reports import RAW, ToolError

sys.path.insert(0, str(sweeps.ROOT / "bench"))
from parity_tally import parse_fixture_listing  # noqa: E402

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


def examples(tree, only):
    """Each program of `tree` at both annotation levels."""
    paths = {path.stem: path for path in sorted((tree / "examples").glob("*.gadt"))}
    options = fixture_options(tree)
    # A listed program that no example matches would lose its options silently.
    missing = sorted((set(only) | options.keys()) - paths.keys())
    if missing:
        raise ToolError(f"the new commit has no examples/{missing[0]}.gadt")
    return [programs.Case(f"{name}/{level}", path.read_bytes().decode(**RAW),
                          ("-no_check", "-no_verif", *options.get(name, ()), *extra))
            for name, path in paths.items() if not only or name in only
            for level, extra in LEVELS.items()]


def run(args):
    commits = sweeps.two_commits(args.base, args.new)
    sys.stdout.flush()
    sweeps.new_directory(args)
    base, new = trees = sweeps.tree_paths(args.dir, commits)
    sweeps.build(commits[0], base, "Main", checker=False)
    sweeps.build(commits[1], new, "Main", "CheckProgramFlags", checker=False)
    cases = examples(new, args.only)
    dropped = ({path.stem for path in (base / "examples").glob("*.gadt")}
               - {path.stem for path in (new / "examples").glob("*.gadt")})
    if dropped:
        print(f"Not compared, because the new commit lacks them: {', '.join(sorted(dropped))}")
    return programs.compare_sides(cases, trees, "p.ml", "export", args)


def main(argv=None):
    parser = programs.arguments(__doc__)
    parser.add_argument("--only", action="append", default=[], metavar="NAME",
                        help="compare only examples/NAME.gadt (repeatable)")
    # The slowest programs take minutes on a busy box.
    parser.set_defaults(timeout=600)
    return programs.finish("compare_exports", run, parser.parse_args(argv))


if __name__ == "__main__":
    programs.unwind_on_sigterm()
    sys.exit(main())

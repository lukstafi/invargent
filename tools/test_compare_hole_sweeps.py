#!/usr/bin/env python3
"""Unit tests for tools/compare_hole_sweeps.py.

They need `git`. The repository is a small one made here, and `dune`, z3, the
compiler and the test executable are scripts, so no test needs InvarGenT."""

import contextlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import compare_hole_sweeps as chs  # noqa: E402

DUNE = """#!/bin/sh
[ -z "$DUNE_BUILD_DIR" ] || exit 1
[ -z "$(cat src/HoleFillTest.ml)" ] || [ -e "$(cat src/HoleFillTest.ml)" ] || exit 1
mkdir -p _build/default/src
cp Main _build/default/src/Main.exe
cp Tests _build/default/src/Tests.exe
"""

# Writes the rows of sweep.json as the wide sweeps would. The test file names a
# file that it needs from the compiler. The one that needs "lenient" words a verdict differently.
TESTS = f"""#!{sys.executable}
import json, os, sys
sweep = json.load(open("sweep.json", encoding="utf-8"))
assert sys.argv[1:] == ["-only-name", "wide sweep"]
if "INVARGENT_TEST_SLICE" in os.environ:
    sys.exit("sliced")
for name, text in sweep["files"].items():
    with open(os.path.join(os.environ["INVARGENT_HOLE_SWEEP_DIR"], name + ".jsonl"), "x",
              encoding="utf-8") as out:
        if open("src/HoleFillTest.ml", encoding="utf-8").read() == "lenient":
            text = text.replace('"Agrees"', '"Agrees at least"')
        if os.environ["INVARGENT_HOLE_SWEEP_AGAIN"]:
            text = "".join(line + "\\n" for line in sweep["again"])
        out.write(text)
print(f"Hole sweep {{os.environ['INVARGENT_HOLE_SWEEP']}} is {{sweep['end']}}")
sys.exit(sweep["status"])
"""

GOOD = {"program": "let f = ? → \u2028", "mark": "=", "verdict": "Agrees", "again": False,
        "undecided": False, "wrong": []}


def wrong(program, *items):
    return {"program": program, "mark": "!", "verdict": "wrong: " + ", ".join(items),
            "again": False, "undecided": False, "wrong": list(items)}


def text(*rows):
    return "".join(json.dumps(row, ensure_ascii=False) + "\n" for row in rows)


class CompareHoleSweepsTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.repo = self.root / "repo"
        self.repo.mkdir()
        self.script(self.root / "bin" / "dune", DUNE)
        self.script(self.root / "bin" / "z3", "#!/bin/sh\necho 1.0\n")
        self.script(self.repo / "Tests", TESTS)
        self.script(self.repo / "Main", "#!/bin/sh\n")
        self.script(self.repo / "src" / "HoleFillTest.ml", "")
        self.script(self.repo / "src" / "GuardFillTest.ml", "")
        self.git("init", "-q")
        path = f"{self.root / 'bin'}{os.pathsep}{os.environ['PATH']}"
        for patch in (mock.patch.object(chs, "ROOT", self.repo),
                      mock.patch.dict(os.environ, {"PATH": path, "INVARGENT_TEST_SLICE": "1/2",
                                                   "DUNE_BUILD_DIR": "elsewhere"})):
            patch.start()
            self.addCleanup(patch.stop)
        self.runs = 0

    def script(self, path, content):
        path.parent.mkdir(exist_ok=True)
        path.write_text(content, encoding="utf-8")
        path.chmod(0o755)

    def git(self, *args):
        return subprocess.run(
            ["git", "-C", str(self.repo), "-c", "user.name=t", "-c", "user.email=t@example.invalid",
             "-c", "commit.gpgsign=false", *args],
            check=True, capture_output=True, text=True).stdout.strip()

    def commit(self, *rows, status=3, end="complete: all 1 families finished (…)", files=None,
               again=()):
        sweep = {"files": {"a_family": text(*rows)} if files is None else files,
                 "status": status, "end": end, "again": text(*again).split("\n")[:-1]}
        (self.repo / "sweep.json").write_text(json.dumps(sweep), encoding="utf-8")
        self.git("add", "-A")
        self.git("commit", "-q", "--allow-empty", "-m", "a commit")
        return self.git("rev-parse", "HEAD")

    def compare(self, base, new, *seeds, directory=None, judge="new", options=()):
        self.runs += 1
        directory = directory or self.root / f"out{self.runs}"
        with contextlib.redirect_stdout(io.StringIO()) as out, \
             contextlib.redirect_stderr(io.StringIO()) as err:
            status = chs.main([base, new, str(directory), *(seeds or ["7/80"]),
                               "--judge", judge, *map(str, options)])
        return status, out.getvalue() + err.getvalue()

    def test_an_unchanged_pair_passes_with_its_known_disagreement(self):
        commit = self.commit(GOOD, wrong("p ?", "admits 4"))
        status, out = self.compare(commit, "HEAD", "7/80", "8/80", directory=self.root / "a dir")
        self.assertEqual(status, 0, out)
        for name in ("base", "new"):
            self.assertIn(f"{name}: {commit} a commit\n", out)
        self.assertEqual(out.count("== sweep"), 2)
        self.assertNotIn("\n--", out)
        self.assertIn("2 programs on both sides, 0 only in the base", out)
        self.assertIn(f"diff_hole_reports.py '{self.root}/a dir/base-{commit[:12]}/", out)

    def test_only_a_disagreement_that_the_base_lacks_fails(self):
        one = self.commit(GOOD, wrong("p ?", "admits 4"))
        two = self.commit(GOOD, wrong("p ?", "admits 4", "excludes 0"))
        status, out = self.compare(one, two)
        self.assertEqual(status, 1, out)
        self.assertIn("-- a_family\np ?\n", out)
        self.assertEqual(out.count("NEW DISAGREEMENT"), 1)
        self.assertIn("NEW DISAGREEMENT: excludes 0\n", out)
        status, out = self.compare(two, one)
        self.assertEqual(status, 0, out)
        self.assertIn("new:  wrong: admits 4\n", out)
        self.assertIn("Note: the new commit does not contain the base.", out)

    def test_a_changed_verdict_is_shown(self):
        one = self.commit(GOOD)
        two = self.commit({**GOOD, "mark": "i", "verdict": "Incomplete"})
        status, out = self.compare(one, two)
        self.assertEqual(status, 0, out)
        self.assertIn("   base: Agrees\n   new:  Incomplete\n", out)

    def test_a_right_report_that_is_withheld_is_listed(self):
        def rows(first, second, third):
            return [{**GOOD, "program": f"{i} ?", **row} for i, row in enumerate((first, second, third))]
        refused = {"mark": "r", "verdict": "Refused"}
        nothing = {"mark": "-", "verdict": None}
        noted = {"mark": "i", "verdict": "Incomplete"}
        one = self.commit(*rows({}, {}, noted))
        two = self.commit(*rows(noted, refused, nothing))
        three = self.commit(*rows({}, wrong("1 ?", "refuses needlessly"), {}))
        status, out = self.compare(one, two)
        self.assertEqual(status, 0, out)
        # Those withheld come before the other change.
        self.assertEqual([line for line in out.splitlines() if line.endswith(" ?")],
                         ["1 ?", "2 ?", "0 ?"])
        self.assertEqual(out.count("WITHHELD"), 2)
        self.assertIn("\n0 disagreements that the base lacks; 2 right reports of the base withheld; "
                      "0 programs undecided at the time limit\n", out)
        status, out = self.compare(one, three)
        self.assertEqual(status, 1, out)
        self.assertIn("\n1 disagreements that the base lacks; 1 right reports of the base withheld; "
                      "0 programs undecided at the time limit\n", out)
        self.assertNotIn("WITHHELD", self.compare(two, one)[1])

    def test_one_judge_serves_both(self):
        one = self.commit(GOOD)
        (self.repo / "src" / "HoleFillTest.ml").write_text("lenient", encoding="utf-8")
        (self.repo / "lenient").touch()
        two = self.commit(GOOD)
        for judge, status, shown in (("new", 2, f"does not build with the judge of {two}. If the judge names "
                                               "something that this commit lacks, try another"),
                                     ("base", 0, "HoleFillTest.ml of " + one),
                                     ("each", 0, "   base: Agrees\n   new:  Agrees at least\n")):
            with self.subTest(judge=judge):
                found, out = self.compare(one, two, judge=judge)
                self.assertEqual(found, status, out)
                self.assertIn(shown, out)
                self.assertEqual("\n-- " in out, judge == "each", out)
        # Here the compiler of the base has what the new test needs.
        (self.repo / "src" / "HoleFillTest.ml").write_text("", encoding="utf-8")
        three = self.commit(GOOD)
        status, out = self.compare(three, two)
        self.assertEqual(status, 0, out)
        self.assertNotIn("\n-- ", out)
        self.assertIn("Agrees at least", "".join(path.read_text(encoding="utf-8") for path in
                                                 self.root.glob(f"out{self.runs}/base-*.sweep-*/*.jsonl")))

    def swept(self):
        """The sides that the last comparison swept itself: a reused sweep has no log."""
        return sorted(path.name.split("-")[0]
                      for path in self.root.glob(f"out{self.runs}/*.sweep-*.log"))

    def test_an_unchanged_side_is_reused(self):
        base = self.commit(GOOD, wrong("p ?", "admits 4"))
        one = self.commit(GOOD)
        self.assertEqual(self.compare(base, one)[0], 0)
        two = self.commit(GOOD, wrong("p ?", "admits 4", "excludes 0"))
        fresh = self.compare(base, two)
        self.assertEqual(self.swept(), ["base", "new"])
        status, out = self.compare(base, two, options=["--reuse", self.root / "out1"])
        self.assertEqual(self.swept(), ["new"])
        self.assertEqual(status, 1, out)
        rows = f"out1/base-{base[:12]}.sweep-7-80"
        self.assertIn(f"The sweep 7/80 of {base} is reused from {self.root / rows}\n", out)
        self.assertIn(f"The sweep 7/80 of {two} is new: {self.root / 'out1'} has no finished one", out)
        kept = [line for line in out.replace("/out3/", "/out2/").splitlines()
                if not line.startswith("The sweep ")]
        self.assertEqual(kept, fresh[1].splitlines())
        # The copy serves the next run without the first directory.
        (self.root / "out1").rename(self.root / "gone")
        status, again = self.compare(base, two, options=["--reuse", self.root / "out3"])
        self.assertEqual((status, self.swept()), (1, []), again)

    def test_a_sweep_with_another_input_is_not_reused(self):
        (self.repo / "lenient").touch()
        base = self.commit(GOOD)
        (self.repo / "src" / "HoleFillTest.ml").write_text("lenient", encoding="utf-8")
        new = self.commit(GOOD)
        old = self.root / "old"
        self.assertEqual(self.compare(base, new, directory=old, judge="base")[0], 0)
        reuse = {"judge": "base", "options": ["--reuse", old]}
        self.assertEqual(self.compare(base, new, **reuse)[0], 0)
        self.assertEqual(self.swept(), [])
        self.compare(base, new, "8/80", **reuse)
        self.assertEqual(self.swept(), ["base", "new"])
        self.compare(base, new, judge="base", options=["--reuse", old, "--jobs", 3])
        self.assertEqual(self.swept(), ["base", "new"])
        # Only the judge of the base changes here.
        status, out = self.compare(base, new, judge="new", options=["--reuse", old])
        self.assertEqual((status, self.swept()), (0, ["base", "new"]), out)
        self.assertNotIn("\n-- ", out)
        # The same tree at another commit.
        self.compare(base, self.commit(GOOD), **reuse)
        self.assertEqual(self.swept(), ["new"])
        for name, patch in (("runtime", mock.patch.dict(os.environ, {"OCAMLRUNPARAM": "l=1M"})),
                            ("box", mock.patch.object(chs.platform, "node", lambda: "elsewhere"))):
            with self.subTest(changed=name), patch:
                self.compare(base, new, **reuse)
                self.assertEqual(self.swept(), ["base", "new"])
        for name, content in (("z3", "#!/bin/sh\necho 1.0  # rebuilt\n"),
                              ("dune", DUNE + "echo '# another compiler' >> _build/default/src/Main.exe\n")):
            with self.subTest(changed=name):
                self.script(self.root / "bin" / name, content)
                self.compare(base, new, **reuse)
                self.assertEqual(self.swept(), ["base", "new"])
                self.script(self.root / "bin" / name, DUNE if name == "dune" else "#!/bin/sh\necho 1.0\n")
        self.compare(base, new, **reuse)
        self.assertEqual(self.swept(), [])

    def test_the_sweeps_run_the_solver_of_their_record(self):
        tests = TESTS.replace("assert sys.argv", "import subprocess\n"
                              "subprocess.run(['z3', 'swept'], check=True)\nassert sys.argv")
        self.script(self.repo / "Tests", tests)
        self.script(self.repo / "Main", "#!/bin/sh\nz3 probed\n")
        # From the tree, `bin` leads to one wrong z3. From any other directory, the
        # next entry of the path leads to another.
        for decoy in (self.repo / "bin", self.root / "decoy"):
            self.script(decoy / "z3", "#!/bin/sh\nexit 1\n")
        commit = self.commit(GOOD)
        ran = self.root / "ran"
        self.script(self.root / "bin" / "z3", f"#!/bin/sh\necho \"$1 $0\" >> '{ran}'\n")
        path = os.pathsep.join(["bin", str(self.root / "decoy"), os.environ["PATH"]])
        with contextlib.chdir(self.root), mock.patch.dict(os.environ, {"PATH": path}):
            status, out = self.compare(commit, commit)
        self.assertEqual(status, 0, out)
        calls = [line.split(" ", 1) for line in ran.read_text(encoding="utf-8").splitlines()]
        self.assertEqual({(use, os.path.realpath(path)) for use, path in calls},
                         {(use, os.path.realpath(self.root / "bin" / "z3"))
                          for use in ("--version", "probed", "swept")})

    def test_a_damaged_or_unfinished_sweep_is_not_reused(self):
        base, new = self.commit(GOOD, {**GOOD, "program": "p ?"}), self.commit(GOOD, wrong("p ?", "admits 4"))
        name = f"base-{base[:12]}.sweep-7-80"
        def change_rows(old):
            path = old / name / "a_family.jsonl"
            path.write_text(text(GOOD, wrong("p ?", "admits 4")), encoding="utf-8")
        for damage in (change_rows,
                       lambda old: (old / name / "a_family.jsonl").unlink(),
                       lambda old: (old / name / "b_family.jsonl").touch(),
                       lambda old: (old / f"{name}.json").write_text("{", encoding="utf-8"),
                       lambda old: (old / f"{name}.json").write_text("[]", encoding="utf-8"),
                       # What an interrupted run or one still going has.
                       lambda old: (old / f"{name}.json").rename(old / f"{name}.part")):
            old = self.root / f"old{self.runs}"
            self.assertEqual(self.compare(base, new, directory=old)[0], 1)
            damage(old)
            status, out = self.compare(base, new, options=["--reuse", old])
            # With the changed rows, the disagreement of `new` would be known.
            self.assertEqual((status, self.swept()), (1, ["base"]), out)

    def test_the_second_pass_is_compared_and_kept_apart(self):
        # The second pass contradicts the report of `one`, which `two` withholds.
        refused = {**GOOD, "mark": "r", "verdict": "Refused"}
        one = self.commit(GOOD, again=[{**wrong(GOOD["program"], "excludes u+v+1"), "again": True}])
        two = self.commit(refused, again=[refused])
        status, out = self.compare(one, two)
        self.assertEqual(status, 0, out)
        self.assertIn("0 disagree; 0 judged again\n", out)
        self.assertIn("; 1 right reports of the base withheld", out)
        first = self.root / "out1"
        status, out = self.compare(one, two, options=["--again", "--reuse", first])
        self.assertEqual((status, self.swept()), (0, ["base", "new"]), out)
        self.assertIn("1 disagree; 1 judged again\n", out)
        self.assertIn("; 0 right reports of the base withheld", out)
        status, out = self.compare(two, one, options=["--again", "--reuse", self.root / "out2"])
        self.assertEqual((status, self.swept()), (1, []), out)
        self.assertIn("NEW DISAGREEMENT: excludes u+v+1\n", out)

    def test_an_undecided_program_is_no_agreement(self):
        undecided = {**GOOD, "mark": "u", "verdict": "Undecided", "undecided": True}
        refused = {**GOOD, "mark": "r", "verdict": "Refused"}
        good, stopped, none = (self.commit(row) for row in (GOOD, undecided, refused))
        for base, new, status, sides in ((good, stopped, 3, "new"), (stopped, good, 3, "base"),
                                         (stopped, stopped, 3, "base and new"), (good, good, 0, None)):
            found, out = self.compare(base, new)
            self.assertEqual(found, status, out)
            self.assertEqual(out.count("\nUNDECIDED in "), 1 if sides else 0, out)
            if sides:
                self.assertIn(f"\nUNDECIDED in {sides}: a_family\nlet f = ? ", out)
                self.assertIn("; 1 programs undecided at the time limit\n", out)
        status, out = self.compare(stopped, none)
        self.assertEqual(status, 3, out)
        self.assertIn("; 0 right reports of the base withheld; ", out)
        # A disagreement counts beside an undecided program.
        both = self.commit(undecided, wrong("p ?", "admits 4"))
        self.assertEqual(self.compare(good, both)[0], 1)

    def test_only_the_second_pass_is_unconfirmed_by_an_undecided_base(self):
        found = {**wrong(GOOD["program"], "excludes u+1"), "undecided": True}
        more = wrong(GOOD["program"], "excludes u+1", "excludes u+4")
        base = self.commit(found)
        for row, status in (({**more, "again": True}, 3), ({**more, "undecided": True}, 3), (more, 1)):
            result, out = self.compare(base, self.commit(row))
            self.assertEqual(result, status, out)
            self.assertIn("UNDECIDED in base", out)
            self.assertEqual("UNCONFIRMED, since the base is undecided: excludes u+4\n" in out,
                             status == 3, out)
            self.assertNotIn("undecided: excludes u+1\n", out)

    def test_a_judge_without_the_second_pass(self):
        row = {key: value for key, value in GOOD.items() if key != "again"}
        old = self.commit(row, again=[row])
        status, out = self.compare(old, old)
        self.assertEqual(status, 0, out)
        self.assertIn("; 0 judged again\n", out)
        status, out = self.compare(old, old, options=["--again"])
        self.assertEqual(status, 2, out)
        self.assertIn("a judge without the second pass", out)

    def test_a_run_that_fails_leaves_its_finished_sweeps(self):
        base = self.commit(GOOD)
        unfinished = self.commit(GOOD, status=1)
        self.assertEqual(self.compare(base, unfinished)[0], 2)
        first = self.root / "out1"
        self.assertEqual([path.name for path in first.glob("*.json")], [f"base-{base[:12]}.sweep-7-80.json"])
        status, out = self.compare(base, unfinished, options=["--reuse", first])
        self.assertEqual((status, self.swept()), (2, ["new"]), out)
        status, out = self.compare(base, base, options=["--reuse", self.root / "nowhere"])
        self.assertEqual(status, 2, out)
        self.assertIn(f"no directory {self.root / 'nowhere'} to reuse", out)
        self.assertFalse((self.root / f"out{self.runs}").exists())

    def test_a_program_of_one_side(self):
        one = self.commit(GOOD)
        two = self.commit(GOOD, {**GOOD, "program": "q ?"})
        three = self.commit(GOOD, wrong("q ?", "refuses needlessly"))
        status, out = self.compare(one, two)
        self.assertEqual(status, 0, out)
        self.assertIn("1 only in the new commit", out)
        status, out = self.compare(one, three)
        self.assertEqual(status, 1, out)
        self.assertIn("   base: not drawn\n", out)
        self.assertEqual(self.compare(three, one)[0], 0)

    def test_a_sweep_that_shows_nothing_is_an_error(self):
        good = self.commit(GOOD)
        for message, bad in (
                ("did not finish", self.commit(GOOD, status=1)),
                ("did not finish", self.commit(GOOD, end="INCOMPLETE: 0 of 1 families finished")),
                ("1 files of rows for 2 families",
                 self.commit(GOOD, end="complete: all 2 families finished")),
                ("may lack INVARGENT_HOLE_SWEEP_DIR", self.commit(files={})),
                ("share no program", self.commit({**GOOD, "program": "q ?"}))):
            for pair in ((good, bad), (bad, good)):
                with self.subTest(message=message, pair=pair):
                    status, out = self.compare(*pair)
                    self.assertEqual(status, 2, out)
                    self.assertIn(message, out)

    def test_a_family_can_judge_nothing_but_needs_its_file(self):
        end = "complete: all 2 families finished"
        populated = {"a_family": text(GOOD)}
        empty = self.commit(files={**populated, "b_family": ""}, end=end)
        missing = self.commit(files=populated, end=end)
        status, out = self.compare(empty, empty)
        self.assertEqual(status, 0, out)
        status, out = self.compare(empty, missing)
        self.assertEqual(status, 2, out)
        self.assertIn("1 files of rows for 2 families", out)

    def test_a_compiler_whose_checker_does_not_work_is_an_error(self):
        good = self.commit(GOOD)
        self.script(self.repo / "Main", "#!/bin/sh\necho no solver\nexit 2\n")
        status, out = self.compare(good, self.commit(GOOD))
        self.assertEqual(status, 2, out)
        self.assertIn("fails the checker's probe: no solver", out)

    def test_uncommitted_changes_stop_a_comparison_of_the_checkout(self):
        one = self.commit(GOOD)
        two = self.commit(GOOD, wrong("p ?", "admits 4"))
        # The caller may have told git to hide untracked files.
        self.git("config", "status.showUntrackedFiles", "no")
        (self.repo / "new_file").touch()
        status, out = self.compare(one, two)
        self.assertEqual(status, 2, out)
        self.assertIn("uncommitted changes", out)
        self.assertEqual(self.compare(one, one)[0], 0)

    def test_the_directory_must_not_exist(self):
        commit = self.commit(GOOD)
        there, link = self.root / "there", self.root / "link"
        there.mkdir()
        link.symlink_to("nowhere")
        for directory in (there, link):
            with self.subTest(directory=directory):
                status, out = self.compare(commit, commit, directory=directory)
                self.assertEqual(status, 2, out)
                self.assertIn("File exists", out)
        self.assertEqual(list(there.iterdir()), [])

    def test_an_unknown_commit_or_seed_is_an_error(self):
        commit = self.commit(GOOD)
        self.assertEqual(self.compare(commit, "nothing")[0], 2)
        for seed in ("7", "7/0", "7/80/9", "../80"):
            with self.subTest(seed=seed), self.assertRaises(SystemExit) as stop:
                self.compare(commit, commit, seed)
            self.assertEqual(stop.exception.code, 2)

    def test_rows_are_read_strictly(self):
        path = self.root / "rows.jsonl"
        # A row as `check_rows` of src/HoleFillTest.ml pins it.
        path.write_text(r'{"program": "let f = fun u -> \"\\?\"", "mark": "!", '
                        r'"verdict": "Admits \"4 u+1\"", "again": false, "wrong": ["admits 4", "admits u+1"]}' + "\n",
                        encoding="utf-8")
        [(program, row)] = chs.read_rows(path).items()
        self.assertEqual((program, row["wrong"]), ('let f = fun u -> "\\?"', ["admits 4", "admits u+1"]))
        path.write_text(text(GOOD), encoding="utf-8")
        self.assertEqual(chs.read_rows(path), {GOOD["program"]: GOOD})
        for content in (text(GOOD)[:-1], text(GOOD, GOOD), text([]), "\n",
                        text({**GOOD, "claim": None}), text({"program": "p"}),
                        *(text({**GOOD, **change}) for change in (
                            {"mark": "x"}, {"mark": "!"}, {"mark": "-"}, {"mark": ["="]},
                            {"verdict": None}, {"again": 0}, {"wrong": ["admits 4"]}, {"wrong": ""},
                            {"mark": "!", "wrong": [4]}, {"program": 1}))):
            with self.subTest(content=content):
                path.write_text(content, encoding="utf-8")
                with self.assertRaises((chs.ToolError, ValueError)):
                    chs.read_rows(path)


if __name__ == "__main__":
    unittest.main()

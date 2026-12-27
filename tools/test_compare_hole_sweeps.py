#!/usr/bin/env python3
"""Unit tests for tools/compare_hole_sweeps.py.

They need `git`. The repository is a small one made here, and `dune`, the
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
        out.write(text)
print(f"Hole sweep {{os.environ['INVARGENT_HOLE_SWEEP']}} is {{sweep['end']}}")
sys.exit(sweep["status"])
"""

GOOD = {"program": "let f = ? → \u2028", "mark": "=", "verdict": "Agrees", "wrong": []}


def wrong(program, *items):
    return {"program": program, "mark": "!", "verdict": "wrong: " + ", ".join(items),
            "wrong": list(items)}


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

    def commit(self, *rows, status=3, end="complete: all 1 families finished (…)", files=None):
        sweep = {"files": {"a_family": text(*rows)} if files is None else files,
                 "status": status, "end": end}
        (self.repo / "sweep.json").write_text(json.dumps(sweep), encoding="utf-8")
        self.git("add", "-A")
        self.git("commit", "-q", "--allow-empty", "-m", "a commit")
        return self.git("rev-parse", "HEAD")

    def compare(self, base, new, *seeds, directory=None, judge="new"):
        self.runs += 1
        directory = directory or self.root / f"out{self.runs}"
        with contextlib.redirect_stdout(io.StringIO()) as out, \
             contextlib.redirect_stderr(io.StringIO()) as err:
            status = chs.main([base, new, str(directory), *(seeds or ["7/80"]),
                               "--judge", judge])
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
        self.assertIn("\n0 disagreements that the base lacks; 2 right reports of the base withheld\n", out)
        status, out = self.compare(one, three)
        self.assertEqual(status, 1, out)
        self.assertIn("\n1 disagreements that the base lacks; 1 right reports of the base withheld\n", out)
        self.assertNotIn("WITHHELD", self.compare(two, one)[1])

    def test_one_judge_serves_both(self):
        one = self.commit(GOOD)
        (self.repo / "src" / "HoleFillTest.ml").write_text("lenient", encoding="utf-8")
        (self.repo / "lenient").touch()
        two = self.commit(GOOD)
        for judge, status, shown in (("new", 2, "does not build with the judge of " + two),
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
                        r'"verdict": "Admits \"4 u+1\"", "wrong": ["admits 4", "admits u+1"]}' + "\n",
                        encoding="utf-8")
        [(program, row)] = chs.read_rows(path).items()
        self.assertEqual((program, row["wrong"]), ('let f = fun u -> "\\?"', ["admits 4", "admits u+1"]))
        path.write_text(text(GOOD), encoding="utf-8")
        self.assertEqual(chs.read_rows(path), {GOOD["program"]: GOOD})
        for content in (text(GOOD)[:-1], text(GOOD, GOOD), text([]), "\n",
                        text({**GOOD, "claim": None}), text({"program": "p"}),
                        *(text({**GOOD, **change}) for change in (
                            {"mark": "x"}, {"mark": "!"}, {"mark": "-"}, {"mark": ["="]},
                            {"verdict": None}, {"wrong": ["admits 4"]}, {"wrong": ""},
                            {"mark": "!", "wrong": [4]}, {"program": 1}))):
            with self.subTest(content=content):
                path.write_text(content, encoding="utf-8")
                with self.assertRaises((chs.ToolError, ValueError)):
                    chs.read_rows(path)


if __name__ == "__main__":
    unittest.main()

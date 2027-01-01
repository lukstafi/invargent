#!/usr/bin/env python3
"""Unit tests for tools/compare_hole_sweeps.py.

They need `git`. The repository is a small one made here, and `dune`, z3, the
compiler and the test executable are scripts, so no test needs InvarGenT."""

import contextlib
import io
import json
import os
from pathlib import Path
import re
import select
import signal
import subprocess
import sys
import tempfile
import threading
import time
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

# Lists the families of sweep.json, or writes the rows of one as its wide sweep
# would. The test file names a file that it needs from the compiler. The one that
# needs "lenient" words a verdict differently. "stop" says how a family fails, that
# it has to meet that of the other side, or that no other may run beside it.
TESTS = f"""#!{sys.executable}
import json, os, re, sys, time
sweep = json.load(open("sweep.json", encoding="utf-8"))
if sys.argv[1:] == ["-only-name", "wide sweep", "-list-names"]:
    print("GuardFill:guards", *sweep["files"], sep="\\n")
    sys.exit(0)
option, name, *alone = sys.argv[1:]
assert option == "-only-exact"
assert alone == ["-runner", "sequential", "-no-cache-filename", "-no-output-file"]
if "INVARGENT_TEST_SLICE" in os.environ:
    sys.exit("sliced")
text, stop = sweep["files"][name], sweep["stop"].get(name)
if stop == "sleep":
    time.sleep(600)
rows = os.path.dirname(os.environ["INVARGENT_HOLE_SWEEP_DIR"])
alone = os.path.join(rows, "alone")
if stop == "alone":
    open(alone, "x").close()
    time.sleep(1)
    os.remove(alone)
if stop == "meet":
    # Finishes only while the same family of the other side runs.
    if os.path.exists(alone):
        sys.exit(2)
    met = "met-" + re.sub("[^A-Za-z0-9]", "_", name)
    open(os.path.join(rows, met + os.path.basename(os.getcwd())), "x").close()
    while sum(entry.startswith(met) for entry in os.listdir(rows)) < 2:
        time.sleep(0.02)
if text is not None:
    with open(os.path.join(os.environ["INVARGENT_HOLE_SWEEP_DIR"],
                           re.sub("[^A-Za-z0-9]", "_", name) + ".jsonl"), "x", encoding="utf-8") as out:
        if open("src/HoleFillTest.ml", encoding="utf-8").read() == "lenient":
            text = text.replace('"Agrees"', '"Agrees at least"')
        if os.environ["INVARGENT_HOLE_SWEEP_AGAIN"]:
            text = "".join(line + "\\n" for line in sweep["again"])
        out.write(text)
if stop == "exit":
    sys.exit(2)
end = "INCOMPLETE: 0 of 1 families finished" if stop == "incomplete" else "complete: all 1 families finished (…)"
print(f"Hole sweep {{os.environ['INVARGENT_HOLE_SWEEP']}} is {{end}}")
sys.exit(1 if stop == "incomplete" else sweep["status"])
"""

A, B, C = "HoleFill:#1: wide sweep:a", "HoleFill:#1: wide sweep:b", "HoleFill:#2: wide sweep:c"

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
        os.environ.pop("OCAMLRUNPARAM", None)  # The patch above restores it.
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

    def commit(self, *rows, status=3, files=None, again=(), stop=None):
        """A commit whose sweep has the family A with these `rows`, or the `files`."""
        sweep = {"files": {A: text(*rows)} if files is None else files,
                 "status": status, "again": text(*again).split("\n")[:-1], "stop": stop or {}}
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
        self.assertIn(f"-- {A}\np ?\n", out)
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

    def swept_families(self):
        """What the last comparison swept itself: a reused family has no log."""
        names = {chs.file_name(name)[:-len(".jsonl")]: name for name in (A, B, C)}
        return sorted((path.parent.name.split("-")[0], names[path.stem])
                      for path in self.root.glob(f"out{self.runs}/*.sweep-*.logs/*.log"))

    def swept(self):
        return sorted({side for side, _ in self.swept_families()})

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
        self.assertIn(f"The sweep 7/80 of {base}: 1 of 1 families are reused from {self.root / 'out1'}\n", out)
        self.assertIn(f"The sweep 7/80 of {two}: 0 of 1 families are reused from {self.root / 'out1'}\n"
                      f"  base-{base[:12]}.sweep-7-80.json is the nearest. It differs in:\n"
                      f"    commit: \"{base}\" there, \"{two}\" here\n", out)
        kept = [line for line in out.replace("/out3/", "/out2/").splitlines()
                if not line.startswith(("The sweep ", "  base-", "    commit: "))]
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
        # The number of workers decides no verdict.
        self.compare(base, new, judge="base", options=["--reuse", old, "--jobs", 3])
        self.assertEqual(self.swept(), [])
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

    def test_the_input_that_differs_is_named(self):
        commit = self.commit(GOOD, again=[GOOD])
        old = self.root / "old"
        self.assertEqual(self.compare(commit, commit, "7/80", "9/80", directory=old)[0], 0)
        reuse = ["--reuse", old]
        nearest = f"  base-{commit[:12]}.sweep-7-80.json is the nearest. It differs in:\n"
        variable = "INVARGENT_HOLE_SWEEP"
        for seed, options, lines in (
                ("7/80", ["--again"], f'    settings {variable}_AGAIN: "" there, "1" here\n'),
                # The record of 7/80 comes first, but it differs in the seed too.
                ("9/80", ["--again"], f'    settings {variable}_AGAIN: "" there, "1" here\n'),
                ("8/80", [], f'    settings {variable}: "7/80" there, "8/80" here\n')):
            out = self.compare(commit, commit, seed, options=[*reuse, *options])[1]
            # The line after the last difference starts something else.
            near = nearest.replace("7-80", "9-80") if seed == "9/80" else nearest
            self.assertRegex(out, "(?m)" + re.escape(near + lines) + r"\S")
        with mock.patch.dict(os.environ, {"OCAMLRUNPARAM": "l=1M"}):
            self.assertIn(nearest + '    runtime OCAMLRUNPARAM: nothing there, "l=1M" here\n',
                          self.compare(commit, commit, options=reuse)[1])
        # A value that is long is left out.
        self.script(self.root / "bin" / "z3", "#!/bin/sh\necho 2.0\n")
        self.assertRegex(self.compare(commit, commit, options=reuse)[1],
                         "(?m)" + re.escape(nearest + "    solver\n") + r"\S")
        self.script(self.root / "bin" / "z3", "#!/bin/sh\necho 1.0\n")
        self.assertNotIn("nearest", self.compare(commit, commit, options=reuse)[1])
        for path in old.glob("*/*.jsonl"):
            path.unlink()
        self.assertIn(f"  base-{commit[:12]}.sweep-7-80.json would serve, but it is damaged.\n",
                      self.compare(commit, commit, options=reuse)[1])
        for path in old.glob("*.json"):
            path.unlink()
        self.assertIn("  It has no record that can be read.\n",
                      self.compare(commit, commit, options=reuse)[1])

    def test_a_record_that_appears_meanwhile_is_not_called_damaged(self):
        commit = self.commit(GOOD)
        self.compare(commit, commit)
        old, records = self.root / "out1", []
        for path in old.glob("*.json"):
            records.append((path.rename(path.with_suffix(".later")), path))
        find = chs.earlier

        def then_published(*args):
            found = find(*args)
            while records:
                hidden, path = records.pop()
                hidden.rename(path)
            return found

        with mock.patch.object(chs, "earlier", then_published):
            status, out = self.compare(commit, commit, options=["--reuse", old])
        self.assertEqual(status, 0, out)
        self.assertNotIn("damaged", out)
        self.assertIn("  It has no record that can be read.\n", out)

    def test_a_merge_that_no_ref_names_is_compared(self):
        first = self.commit(GOOD)
        (self.repo / "sibling").write_text("one", encoding="utf-8")
        master = self.commit(GOOD)
        self.git("checkout", "-q", "-b", "topic", first)
        topic = self.commit(GOOD, wrong("p ?", "admits 4"))
        before = self.git("for-each-ref"), self.git("status", "--porcelain")
        status, out = self.compare(master, topic, options=["--merge", master])
        self.assertEqual(status, 1, out)
        self.assertIn(f" Merge {master} into {topic}\n", out)
        self.assertNotIn("does not contain the base", out)
        # The build has the files of both.
        [tree] = (path for path in (self.root / "out1").glob("new-*") if (path / "sweep.json").exists())
        self.assertTrue((tree / "sibling").exists())
        self.assertIn("p ?", (tree / "sweep.json").read_text(encoding="utf-8"))
        self.assertEqual((self.git("for-each-ref"), self.git("status", "--porcelain")), before)
        # Another run makes the same commit.
        with mock.patch.dict(os.environ, {"GIT_AUTHOR_NAME": "someone", "TZ": "Asia/Tokyo"}):
            status, again = self.compare(master, topic, options=["--merge", master,
                                                                 "--reuse", self.root / "out1"])
        self.assertEqual((status, self.swept()), (1, []), again)
        merge = re.search("(?m)^new: .* Merge .*$", out)[0]
        self.assertIn(merge + "\n", again)
        self.assertIn("NEW DISAGREEMENT: admits 4\n", again)
        # An unset variable of the caller must not compare the branch as it is.
        self.assertEqual(self.compare(master, topic, options=["--merge", ""])[0], 2)
        # Another worktree moves the branch after the tool first reads it.
        resolve, read = chs.resolve, []

        def moving(name):
            read.append(name)
            return resolve(name if read.count(name) == 1 else topic)

        self.git("branch", "main-line", master)
        with mock.patch.object(chs, "resolve", moving):
            status, out = self.compare("main-line", topic, options=["--merge", "main-line"])
        self.assertEqual(status, 1, out)
        self.assertIn(f" Merge {master} into {topic}\n", out)
        self.git("branch", "-D", "main-line")
        # A branch that is checked out must be committed here too.
        (self.repo / "new_file").touch()
        for new, merge in ((topic, master), (master, topic)):
            status, out = self.compare(master, new, options=["--merge", merge])
            self.assertEqual(status, 2, out)
            self.assertIn("uncommitted changes", out)
        (self.repo / "new_file").unlink()
        (self.repo / "sibling").write_text("two", encoding="utf-8")
        status, out = self.compare(master, self.commit(GOOD), options=["--merge", master])
        self.assertEqual(status, 2, out)
        self.assertIn(f"{master} does not merge into ", out)
        self.assertIn(": conflicts in sibling\n", out)

    def test_the_sweeps_run_the_solver_of_their_record(self):
        tests = TESTS.replace("text, stop =", "import subprocess\n"
                              "subprocess.run(['z3', 'swept'], check=True)\ntext, stop =")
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

    def test_the_builds_are_dropped_and_the_sweeps_can_be_reused(self):
        one, two = self.commit(GOOD), self.commit(GOOD, wrong("p ?", "admits 4"))
        status, out = self.compare(one, two)
        self.assertEqual(status, 1, out)
        names = {path.name for path in (self.root / "out1").iterdir()}
        status, out = self.compare(one, two, options=["--drop-builds"])
        self.assertEqual(status, 1, out)
        # The command would run the builds.
        self.assertNotIn("diff_hole_reports.py", out)
        self.assertEqual(names - {path.name for path in (self.root / "out2").iterdir()},
                         {f"base-{one[:12]}", f"new-{two[:12]}"})
        self.assertEqual({path.name for path in (self.root / "out1").iterdir()}, names)
        status, out = self.compare(one, two, options=["--reuse", self.root / "out2"])
        self.assertEqual((status, self.swept()), (1, []), out)
        self.assertEqual(out.count("1 of 1 families are reused"), 2, out)
        # A failed run keeps its builds, which can show why.
        status, out = self.compare(one, self.commit({**GOOD, "program": "q ?"}), options=["--drop-builds"])
        self.assertEqual(status, 2, out)
        self.assertEqual(len(list((self.root / "out4").glob("*/sweep.json"))), 2)

    def test_a_damaged_or_unfinished_sweep_is_not_reused(self):
        base, new = self.commit(GOOD, {**GOOD, "program": "p ?"}), self.commit(GOOD, wrong("p ?", "admits 4"))
        name = f"base-{base[:12]}.sweep-7-80"
        def change_rows(old):
            path = old / name / chs.file_name(A)
            path.write_text(text(GOOD, wrong("p ?", "admits 4")), encoding="utf-8")
        for damage in (change_rows,
                       lambda old: (old / name / chs.file_name(A)).unlink(),
                       lambda old: (old / f"{name}.json").write_text("{", encoding="utf-8"),
                       lambda old: (old / f"{name}.json").write_text("[]", encoding="utf-8"),
                       # What a run has that stopped before a family finished.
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
                self.assertIn(f"\nUNDECIDED in {sides}: {A}\nlet f = ? ", out)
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

    def test_a_family_that_does_not_finish_is_named_and_the_others_are_compared(self):
        files = {A: text(GOOD), B: text({**GOOD, "program": "b ?"})}
        good = self.commit(files=files)
        for stop, reason in (("sleep", "passed its limit of 1 s"), ("exit", "stopped with status 2"),
                             ("incomplete", "stopped with status 1")):
            # Neither the rows that B leaves nor its missing ones may count.
            bad = self.commit(files={**files, B: text(wrong("b ?", "admits 4"))}, stop={B: stop})
            for base, new, side in ((good, bad, "new"), (bad, good, "base")):
                with self.subTest(stop=stop, side=side), \
                     mock.patch.object(chs, "family_seconds", lambda seed: 1 if stop == "sleep" else 60):
                    status, out = self.compare(base, new, "7/80", "8/80")
                    self.assertEqual(status, 4, out)
                    self.assertEqual(out.count("\n1 of 2 families are compared\n"), 2, out)
                    self.assertEqual(out.count("1 programs on both sides, 0 only in the base, 0 only"), 2)
                    self.assertIn(f"\nNOT COMPARED in 8/80: {B}: {side} {reason}; see ", out)
                    self.assertEqual(out.splitlines()[-1], "INCOMPLETE: 2 families are not compared: "
                                     f"7/80 {B} ({side}); 8/80 {B} ({side})")

    def test_a_new_disagreement_outranks_a_missing_family(self):
        files = {A: text(GOOD), B: ""}
        base = self.commit(files=files)
        new = self.commit(files={**files, A: text(wrong(GOOD["program"], "admits 4"))}, stop={B: "exit"})
        status, out = self.compare(base, new)
        self.assertEqual(status, 1, out)
        self.assertTrue(out.splitlines()[-1].startswith("INCOMPLETE: 1 families"), out)

    def test_a_new_disagreement_without_a_shared_program_counts(self):
        # A stops, and B has programs on the new side alone.
        base = self.commit(files={A: text(GOOD), B: ""})
        new = self.commit(files={A: text(GOOD), B: text(wrong("b ?", "admits 4"))}, stop={A: "exit"})
        status, out = self.compare(base, new)
        self.assertEqual(status, 1, out)
        self.assertIn("NEW DISAGREEMENT: admits 4\n", out)
        self.assertEqual(out.splitlines()[-1],
                         f"INCOMPLETE: 1 families are not compared: 7/80 {A} (new)")
        # Here only the new test has B, and --family leaves A out.
        base = self.commit(GOOD)
        status, out = self.compare(base, self.commit(files={A: text(GOOD), B: text(wrong("b ?", "admits 4"))}),
                                   judge="each", options=["--family", B])
        self.assertEqual(status, 1, out)
        self.assertEqual(out.splitlines()[-1],
                         "INCOMPLETE: 1 families are not compared: 1 left out by --family")

    def test_a_sweep_without_a_finished_family_does_not_stop_the_next(self):
        bad = self.commit(GOOD, stop={A: "exit"})
        status, out = self.compare(bad, bad, "7/80", "8/80")
        self.assertEqual(status, 4, out)
        self.assertEqual(out.count("\n0 of 1 families are compared\n"), 2, out)
        self.assertIn(f"8/80 {A} (base and new)\n", out)
        # B finishes, but it has no program.
        bad = self.commit(files={A: text(GOOD), B: ""}, stop={A: "exit"})
        status, out = self.compare(bad, bad, "7/80", "8/80")
        self.assertEqual(status, 4, out)
        self.assertEqual(out.count("\n1 of 2 families are compared\n"), 2, out)

    def test_a_missing_family_runs_alone_and_joins_the_others(self):
        # The stub stops while a file is there that no commit has.
        broken = self.root / "broken"
        tests = TESTS.replace("text, stop =", f"if name == {B!r} and os.path.exists({str(broken)!r}):\n"
                              "    sys.exit(2)\ntext, stop =")
        self.script(self.repo / "Tests", tests)
        files = {A: text(GOOD), B: text({**GOOD, "program": "b ?"}), C: text({**GOOD, "program": "c ?"})}
        base = self.commit(files=files)
        new = self.commit(files={**files, B: text(wrong("b ?", "admits 4"))})
        fresh, whole = self.compare(base, new)
        broken.touch()
        status, out = self.compare(base, new)
        self.assertEqual(status, 4, out)
        [command] = [line for line in out.splitlines() if "ANOTHER_DIR" in line]
        self.assertIn(f"{base} {new} ANOTHER_DIR 7/80 --jobs 2 --judge new --reuse {self.root / 'out2'}",
                      command)
        broken.unlink()
        self.runs += 1
        with contextlib.redirect_stdout(io.StringIO()) as printed:
            status = chs.main(command.replace("ANOTHER_DIR", str(self.root / "out3")).split()[3:])
        out = printed.getvalue()
        self.assertEqual((fresh, status), (1, 1), out)
        self.assertEqual(self.swept_families(), [("base", B), ("new", B)])
        self.assertEqual([line for line in out.replace("/out3/", "/out1/").splitlines()
                          if not line.startswith("The sweep ")], whole.splitlines())

    def test_a_named_family_is_swept_again_and_the_others_are_reused(self):
        files = {A: text(GOOD), B: text({**GOOD, "program": "b ?"}), C: ""}
        base, new = self.commit(files=files), self.commit(files=files)
        status, out = self.compare(base, new, options=["--family", B])
        self.assertEqual(status, 4, out)
        self.assertEqual(self.swept_families(), [("base", B), ("new", B)])
        self.assertIn("\n1 of 3 families are compared\n", out)
        self.assertEqual(out.splitlines()[-1],
                         "INCOMPLETE: 2 families are not compared: 2 left out by --family")
        # B is there, but it is swept again. A is not, and joins it.
        status, out = self.compare(base, new, options=["--family", A, "--family", B,
                                                       "--reuse", self.root / "out1"])
        self.assertEqual(status, 4, out)
        self.assertEqual(self.swept_families(), [("base", A), ("base", B), ("new", A), ("new", B)])
        status, out = self.compare(base, new, options=["--family", C, "--reuse", self.root / "out2"])
        self.assertEqual((status, self.swept_families()), (0, [("base", C), ("new", C)]), out)
        status, out = self.compare(base, new, options=["--family", "b"])
        self.assertEqual(status, 2, out)
        self.assertIn(f"no family 'b'. The names are:\n  {A}\n  {B}\n  {C}\n", out)

    def test_a_family_of_another_build_does_not_join(self):
        files = {A: text(GOOD), B: text({**GOOD, "program": "b ?"})}
        base, one = self.commit(files=files), self.commit(files=files, stop={B: "exit"})
        self.assertEqual(self.compare(base, one)[0], 4)
        two = self.commit(files=files)
        status, out = self.compare(base, two, options=["--family", B, "--reuse", self.root / "out1"])
        self.assertEqual(status, 4, out)
        self.assertEqual(out.splitlines()[-1],
                         "INCOMPLETE: 1 families are not compared: 1 left out by --family")

    def test_the_limit_grows_with_the_count_unless_it_is_given(self):
        self.assertEqual([chs.family_seconds(seed) for seed in ("7/20", "4242/80")], [1200, 3000])
        slow = self.commit(GOOD, stop={A: "sleep"})
        status, out = self.compare(slow, slow, options=["--timeout", 1])
        self.assertEqual(status, 4, out)
        self.assertIn(f"{A}: base passed its limit of 1 s; see ", out)
        good = self.commit(GOOD)
        for limit in ("0", "-1", "nan", "inf"):
            with self.subTest(limit=limit), self.assertRaises(SystemExit) as stop:
                self.compare(good, good, options=[f"--timeout={limit}"])
            self.assertEqual(stop.exception.code, 2)

    def test_a_number_of_workers_is_positive(self):
        good = self.commit(GOOD)
        for jobs in ("0", "-2"):
            with self.subTest(jobs=jobs), self.assertRaises(SystemExit) as stop:
                self.compare(good, good, options=[f"--jobs={jobs}"])
            self.assertEqual(stop.exception.code, 2)
            self.assertFalse((self.root / f"out{self.runs}").exists())

    def test_an_unforeseen_error_is_no_disagreement(self):
        good = self.commit(GOOD)
        with mock.patch.object(chs, "compare", side_effect=ZeroDivisionError("unforeseen")):
            status, out = self.compare(good, good)
        self.assertEqual(status, 2, out)
        self.assertIn("compare_hole_sweeps: unforeseen\n", out)

    def interrupted_start(self, before, command):
        """Run `command` from the first thread of a pool, whose `start` an interrupt cuts
        short after `before(commands)`. The thread waits for the interrupt if `before` is
        None. Return the processes that ran then."""
        start, commands = threading.Thread.start, chs.Commands()
        threads, processes = [], []
        asked, interrupted = threading.Event(), threading.Event()

        def interrupt(thread):
            start(thread)
            threads.append(thread)
            asked.wait(10)
            if before:
                before(commands)
            processes.extend(commands.running)
            raise SystemExit(143)

        def work(log):
            asked.set()
            if not before:
                interrupted.wait(10)
            commands.run(command, log, self.root, 60)

        with mock.patch.object(threading.Thread, "start", interrupt), self.assertRaises(SystemExit):
            commands.in_parallel(1, work, [self.root / f"log{before is None}"])
        interrupted.set()
        # The executor does not know this thread.
        threads[0].join(10)
        self.assertFalse(threads[0].is_alive())
        self.assertEqual(commands.running, set())
        return processes

    def test_an_interrupt_kills_the_command_of_a_thread_that_the_pool_does_not_know(self):
        def until_it_runs(commands):
            for _ in range(1000):
                if commands.running:
                    return
                time.sleep(0.01)

        [process] = self.interrupted_start(until_it_runs, ["sleep", "30"])
        self.assertEqual(process.returncode, -signal.SIGKILL)

    def test_no_command_starts_after_an_interrupt(self):
        ran = self.root / "ran"
        self.assertEqual(self.interrupted_start(None, ["touch", str(ran)]), [])
        self.assertFalse(ran.exists())

    def test_a_group_is_killed_once(self):
        wait = subprocess.Popen.wait
        # The stop comes when the limit is reached, after the kill at the limit, or when
        # the command has ended by a signal.
        for command, stops_at in (("sleep 30", 1), ("sleep 30", 2), ("kill -KILL $$", 1)):
            with self.subTest(command=command, stops_at=stops_at):
                commands, cause, calls, killed = chs.Commands(), chs.ToolError("the cause"), [], []

                def stopping(process, timeout=None):
                    calls.append(timeout)
                    try:
                        return wait(process, timeout)
                    finally:
                        if len(calls) == stops_at:
                            commands.stop(cause)

                def kill(process, kill=chs.kill):
                    killed.append(process)
                    kill(process)

                with mock.patch.object(subprocess.Popen, "wait", stopping), \
                     mock.patch.object(chs, "kill", kill), self.assertRaises(chs.ToolError):
                    commands.run(["sh", "-c", command], self.root / f"log{command[0]}{stops_at}",
                                 self.root, 0.2 if command == "sleep 30" else 10)
                self.assertEqual(len(killed), 1)

    def test_a_kill_repeats_on_macos_until_no_process_is_alive(self):
        for platform, answers, calls in (("darwin", [None, None, PermissionError], 3),
                                         ("darwin", [None, ProcessLookupError], 2),
                                         ("darwin", [None] * 2000, 1001),
                                         ("linux", [None] * 2000, 1)):
            with self.subTest(platform=platform, calls=calls), \
                 mock.patch.object(sys, "platform", platform), \
                 mock.patch.object(time, "sleep"), \
                 mock.patch.object(os, "killpg", side_effect=answers) as killpg:
                chs.kill(mock.Mock(pid=7))
                self.assertEqual(killpg.mock_calls, [mock.call(7, signal.SIGKILL)] * calls)

    # A container may never reap the orphans that this test makes.
    @unittest.skipUnless(sys.platform == "darwin", "only macOS misses such a child")
    def test_a_kill_reaches_a_child_whose_fork_is_under_way(self):
        # Each process holds the pipe open until it ends.
        forks = ("import os, time\nos.write(1, b'.')\n"
                 "for _ in range(20):\n    if not os.fork(): break\ntime.sleep(60)")
        for attempt in range(40):
            with subprocess.Popen([sys.executable, "-S", "-c", forks], stdout=subprocess.PIPE,
                                  start_new_session=True) as process:
                process.stdout.read(1)
                time.sleep(attempt / 10000)
                try:
                    chs.kill(process)
                    ended, _, _ = select.select([process.stdout], [], [], 5)
                finally:
                    with contextlib.suppress(ProcessLookupError, PermissionError):
                        os.killpg(process.pid, signal.SIGKILL)
                self.assertTrue(ended, f"a process outlived the kill in attempt {attempt}")

    def test_a_stopped_run_tells_what_stopped_it(self):
        # B fails while A, whose result is read first, still has a command to start.
        commands, stopped = chs.Commands(), threading.Event()

        def work(name):
            if name == "b":
                commands.stop(chs.ToolError("the cause"))
                stopped.set()
            stopped.wait(10)
            commands.run(["true"], self.root / name, self.root, 60)

        with self.assertRaisesRegex(chs.ToolError, "the cause"):
            commands.in_parallel(2, work, "ab")

    def test_both_sides_of_a_family_run_together(self):
        base, new = (self.commit(files={A: text(GOOD), B: ""}, stop={A: "meet", B: "meet"})
                     for _ in range(2))
        status, out = self.compare(base, new, options=["--timeout", 10])
        self.assertEqual(status, 0, out)
        # B starts first. Its base side finishes at once, and A must still wait.
        uneven = self.commit(files={A: text(GOOD), B: ""}, stop={A: "meet", B: "alone"})
        base = self.commit(files={A: text(GOOD), B: ""}, stop={A: "meet"})
        status, out = self.compare(base, uneven, options=["--timeout", 10])
        self.assertEqual(status, 0, out)

    def test_a_run_that_fails_leaves_its_finished_families(self):
        base = self.commit(GOOD)
        # Its judge writes no rows.
        failing = self.commit(files={A: None})
        self.assertEqual(self.compare(base, failing, options=["--jobs", 1])[0], 2)
        first = self.root / "out1"
        self.assertEqual([path.name for path in first.glob("*.json")], [f"base-{base[:12]}.sweep-7-80.json"])
        status, out = self.compare(base, failing, options=["--reuse", first])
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
        for message, bad in (("may lack INVARGENT_HOLE_SWEEP_DIR", self.commit(files={A: None})),
                             ("lists no families of hole sweeps", self.commit(files={})),
                             ("share no program", self.commit({**GOOD, "program": "q ?"}))):
            for pair in ((good, bad), (bad, good)):
                with self.subTest(message=message, pair=pair):
                    status, out = self.compare(*pair)
                    self.assertEqual(status, 2, out)
                    self.assertIn(message, out)

    def test_a_family_can_judge_nothing_but_needs_its_file(self):
        empty = self.commit(files={A: text(GOOD), B: ""})
        missing = self.commit(files={A: text(GOOD), B: None})
        status, out = self.compare(empty, empty)
        self.assertEqual(status, 0, out)
        status, out = self.compare(empty, missing)
        self.assertEqual(status, 2, out)
        self.assertIn(f"{B} of {missing} writes no rows", out)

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

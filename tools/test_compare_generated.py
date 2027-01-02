#!/usr/bin/env python3
"""Unit tests for tools/compare_generated.py.

They need `git`. The repository is a small one made here, and `dune`, `ocamlc` and
the compiler are scripts, so no test needs InvarGenT. The tests of `--relate` need
z3, and the others have a script in its place."""

import contextlib
import fcntl
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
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

import compare_generated as cg  # noqa: E402
import compare_hole_sweeps as sweeps  # noqa: E402
import relate_types  # noqa: E402

DUNE = """#!/bin/sh
[ "$*" = "build --root . ./src/Main.exe" ] || exit 1
mkdir -p _build/default/src
cp Main _build/default/src/Main.exe
"""

# A compiler that looks up what to do for each program. It writes a line into
# `runs` beside itself, so that a test can count the runs.
MAIN = f"""#!{sys.executable}
import fcntl, os, signal, subprocess, sys, time

# The process holds a lock on the file `child` until it ends.
def start_child():
    with open("../../../child", "a") as lock:
        fcntl.flock(lock, fcntl.LOCK_SH)
        subprocess.Popen(["sleep", "60"], pass_fds=[lock.fileno()])

if "-holes_json" in sys.argv:
    sys.exit(0)
assert sys.argv[1:] == ["-check_timeout", "0", "p.gadt"], sys.argv
assert not any(name.startswith("INVARGENT_") for name in os.environ)
with open("p.gadt", encoding="utf-8") as program:
    source = program.read()
with open(__file__ + ".runs", "a", encoding="utf-8") as runs:
    runs.write(source)
answer = ANSWERS.get(source.strip(), "val f : Bool")
if answer == "sleep":
    start_child()
    time.sleep(60)
if answer == "die":
    start_child()
    os.kill(os.getpid(), signal.SIGKILL)
if not answer.startswith("val"):
    sys.exit("File \\"p.gadt\\", line 1:\\n" + answer)
with open("p.gadti", "w", encoding="utf-8") as out:
    out.write("external val g : Bool\\n\\n" + answer + "\\n")
"""

USAGE = "\nInvarGenT version 1.2. Usage: Main.exe[OPTIONS] source.gadt\n"

GENERATOR = """
def program(rnd):
    return f"p{rnd.randrange(4)} → \\n"
"""


class Repository(unittest.TestCase):
    """A repository whose commits hold a compiler, and the tools beside it."""

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.repo = self.root / "repo"
        self.repo.mkdir()
        self.script("bin/dune", DUNE)
        self.script("bin/z3", "#!/bin/sh\necho 1.0\n")
        self.script("bin/ocamlc", "#!/bin/sh\necho 5.0\n")
        self.git("init", "-q")
        path = f"{self.root / 'bin'}{os.pathsep}{os.environ['PATH']}"
        for patch in (mock.patch.object(sweeps, "ROOT", self.repo),
                      mock.patch.dict(os.environ, {"PATH": path, "INVARGENT_PROFILE": "60"})):
            patch.start()
            self.addCleanup(patch.stop)
        self.runs = 0

    def script(self, name, content):
        path = self.root / name
        path.parent.mkdir(exist_ok=True)
        path.write_text(content, encoding="utf-8")
        path.chmod(0o755)
        return path

    def git(self, *args):
        return subprocess.run(
            ["git", "-C", str(self.repo), "-c", "user.name=t", "-c", "user.email=t@example.invalid",
             "-c", "commit.gpgsign=false", *args],
            check=True, capture_output=True, text=True).stdout.strip()

    def commit(self, main):
        self.script("repo/Main", main)
        self.git("add", "-A")
        self.git("commit", "-q", "--allow-empty", "-m", "a commit")
        return self.git("rev-parse", "HEAD")

    def tool(self, module, *args):
        self.runs += 1
        with contextlib.redirect_stdout(io.StringIO()) as out, \
             contextlib.redirect_stderr(io.StringIO()) as err:
            status = module.main([str(arg) for arg in args])
        return status, out.getvalue() + err.getvalue()


class CompareGeneratedTest(Repository):
    def setUp(self):
        super().setUp()
        self.generator = self.script("generator.py", GENERATOR)

    def compiler(self, **answers):
        """A commit whose compiler gives these answers, and `val f : Bool` to
        every other program."""
        answers = {f"{name} →": answer for name, answer in answers.items()}
        return self.commit(MAIN.replace("ANSWERS", repr(answers)))

    def compare(self, base, new, *options, seeds=("7/4",)):
        return self.tool(cg, base, new, self.root / f"out{self.runs + 1}", *seeds,
                         "--generator", self.generator, *options)

    def ran(self):
        """How many programs each compiler of the last comparison ran."""
        return [len(path.read_text(encoding="utf-8").splitlines()) if path.exists() else 0
                for path in (next(self.root.glob(f"out{self.runs}/{side}-*/_build")) /
                             "default" / "src" / "Main.exe.runs" for side in ("base", "new"))]

    def test_equal_types_pass(self):
        one = self.compiler(p1="No answer in type: a")
        two = self.compiler(p1="No answer in type: b", p9="val f : ()")
        status, out = self.compare(one, two)
        self.assertEqual(status, 0, out)
        self.assertNotIn("\n-- ", out)
        self.assertIn("4 programs: 3 with the same type, 0 lost, 0 with another type, 0 undecided, "
                      "and 1 that the base refuses. Of these, the new commit gives 0 one.", out)

    def test_a_lost_program_fails(self):
        one, two = self.compiler(), self.compiler(p2="No answer in type: a")
        status, out = self.compare(one, two)
        self.assertEqual(status, 1, out)
        self.assertEqual(out.count("-- LOST"), 1)
        self.assertIn("\np2 →\n   base:\n   val f : Bool\n   new: refused: No answer in type: a\n", out)
        # The other way round, the program is gained.
        status, out = self.compare(two, one)
        self.assertEqual(status, 0, out)
        self.assertIn("Of these, the new commit gives 1 one.", out)
        self.assertIn("Note: the new commit does not contain the base.", out)

    def test_another_type_fails(self):
        one, two = self.compiler(), self.compiler(p0="val f : ()")
        status, out = self.compare(one, two)
        self.assertEqual(status, 1, out)
        self.assertIn("-- CHANGED 7-4/", out)
        self.assertIn("\np0 →\n   --- base\n   +++ new\n   -val f : Bool\n   +val f : ()\n", out)

    def test_types_that_differ_only_in_the_order_of_bounds_have_their_own_count(self):
        base = {"p0": "val f : ∃n[1 ≤ n ∧ n ≤ 2]. Integer n", "p1": "val f : ∃n[1 ≤ n ∧\n  n ≤ 2]. A",
                "p2": "val f : ∃n[1 ≤ n ∧ n ≤ 2]. Integer n"}
        new = {"p0": "val f : ∃n[n ≤ 2 ∧ 1 ≤ n]. Integer n", "p1": "val f : ∃n[n ≤ 2 ∧ 1 ≤ n]. A",
               "p2": "val f : ∃n[n ≤ 3 ∧ 1 ≤ n]. Integer n"}
        status, out = self.compare(self.compiler(**base), self.compiler(**new))
        self.assertEqual(status, 1, out)
        self.assertEqual((out.count("-- CHANGED"), out.count("-- REORDERED")), (1, 2), out)
        self.assertLess(out.index("-- CHANGED"), out.index("-- REORDERED"))
        self.assertIn("   -val f : ∃n[1 ≤ n ∧ n ≤ 2]. Integer n\n   +val f : ∃n[n ≤ 2 ∧ 1 ≤ n]. Integer n\n", out)
        self.assertIn("1 with the same type, 0 lost, 3 with another type", out)
        self.assertIn("\nOf the 3 with another type, 2 differ only in the order of the bounds.\n", out)
        # A change of order alone still fails.
        del base["p2"], new["p2"]
        status, out = self.compare(self.compiler(**base), self.compiler(**new))
        self.assertEqual(status, 1, out)
        self.assertNotIn("-- CHANGED", out)

    def test_what_counts_as_another_order_of_bounds(self):
        for one, two, same in (
                ("∀a, b[a ≤ b ∧ 0 ≤ a]. ∃c[c ≤ b ∧ 1 ≤ c]. T", "∀a, b[0 ≤ a ∧ a ≤ b]. ∃c[1 ≤ c ∧ c ≤ b]. T", True),
                ("[a ≤ b ∧ a ≤ b]", "[a ≤ b]", False),
                ("[a ≤ b]", "[b ≤ a]", False),
                ("∀a[a ≤ 1]. ∃b[b ≤ 2]. T", "∀a[b ≤ 2]. ∃b[a ≤ 1]. T", False),
                # An atom must not move into or out of the inner brackets.
                ("[a ∧ ∃k[b ∧ c] ∧ d]", "[a ∧ ∃k[c ∧ b] ∧ d]", True),
                ("[a ∧ ∃k[b ∧ c] ∧ d]", "[a ∧ c] ∧ ∃k[b ∧ d]", False),
                ("[a ∧ ∃k[b ∧ c]]", "[c ∧ ∃k[b ∧ a]]", False)):
            with self.subTest(one=one, two=two):
                results = cg.Result(cg.ANSWER, one), cg.Result(cg.ANSWER, two)
                self.assertEqual(cg.verdict(*results, "type"), "REORDERED" if same else "CHANGED")
                self.assertEqual(cg.verdict(*results, "export"), "CHANGED")

    def test_changed_types_are_related_and_still_fail(self):
        base = {"p0": "val f : ∀n[1 ≤ n]. Integer n → ()", "p1": "val f : ∀n[1 ≤ n]. Integer n → ()",
                "p2": "val f : ∀n. Integer n → ()", "p3": "val f : ∀k, n[1 ≤ k ∧ 1 ≤ n]. T (k, n)"}
        new = {"p0": "val f : ∀k[0 ≤ k]. Integer k → ()", "p1": "val f : ∀n[2 ≤ n]. Integer n → ()",
               "p2": "val f : ∀a. a → ()", "p3": "val f : ∀k, n[1 ≤ n ∧ 1 ≤ k]. T (k, n)"}
        base, new = self.compiler(**base), self.compiler(**new)
        self.script("bin/z3", f'#!/bin/sh\nexec {shutil.which("z3", path=os.environ["PATH"].split(os.pathsep, 1)[1])} "$@"\n')
        status, out = self.compare(base, new, "--relate")
        self.assertEqual(status, 1, out)
        self.assertIn("   +val f : ∀k[0 ≤ k]. Integer k → ()\n   the guard is weaker\n", out)
        self.assertIn("   +val f : ∀n[2 ≤ n]. Integer n → ()\n   the guard is stronger\n", out)
        self.assertIn("   +val f : ∀a. a → ()\n   the type is wider\n", out)
        # The type that differs only in the order of its bounds is in neither group.
        self.assertIn("\nOf the 4 with another type, 1 differ only in the order of the bounds.\n"
                      "2 changed types differ only in the guard: 1 weaker, 1 stronger, 0 equivalent, "
                      "0 unrelated, 0 undecided\n"
                      "1 changed types differ in more than the guard: 1 wider, 0 narrower, 0 equivalent, "
                      "0 unrelated, 0 undecided\n", out)
        with mock.patch.object(relate_types, "CHECK", "(check-sat-using fail)"):
            status, out = self.compare(base, new, "--relate")
        self.assertEqual(status, 1, out)
        self.assertIn("   the guard is undecided (z3 says ", out)
        self.assertIn("0 weaker, 0 stronger, 0 equivalent, 0 unrelated, 2 undecided\n", out)
        status, out = self.compare(base, new)
        self.assertEqual(status, 1, out)
        self.assertNotIn("guard", out)

    def test_a_type_that_cannot_be_related_hides_no_loss(self):
        deep = "Array (" * 5000 + "Bool" + ")" * 5000
        base = self.compiler(p0=f"val f : ∀n[1 ≤ n]. {deep} → Integer n → ()", p1="val f : Integer " + "1" * 5000)
        new = self.compiler(p0=f"val f : ∀n[0 ≤ n]. {deep} → Integer n → ()", p1="val f : Integer 1",
                            p2="No answer in type: a")
        status, out = self.compare(base, new, "--relate")
        self.assertEqual(status, 1, out)
        self.assertEqual(out.count("-- LOST"), 1)
        self.assertIn("   the guard is undecided (RecursionError: ", out)
        self.assertIn("   the type is undecided (ValueError: ", out)
        self.assertIn("\n1 changed types differ only in the guard: 0 weaker, 0 stronger, 0 equivalent, "
                      "0 unrelated, 1 undecided\n", out)

    def test_other_refusals_are_listed_by_what_differs(self):
        place, note = 'File "p.gadt", line {}:\n', "Note: {} because of this.\n"
        old = "Type mismatch\nInteger n9\n" + place.format(2) + note.format("It is n9")
        base = {"p0": "No answer in num: a", "p1": old, "p2": old, "p3": old}
        new = {"p0": "No answer in type: a", "p1": old.replace("It is", "It has to be"),
               "p2": old + "\nTry again.\n" + place.format(3), "p3": old.replace("n9", "n12")}
        one, two = self.compiler(**base), self.compiler(**new)
        # The base refuses everything, which is no error here.
        status, out = self.compare(one, two, "--refusals")
        self.assertEqual(status, 4, out)
        for text in (" differs in the message\np0 →\n   the message:\n   --- base\n   +++ new\n"
                     "   -No answer in num: a\n   +No answer in type: a\n",
                     " differs in the notes\np1 →\n   the notes:\n",
                     " differs in the message and the place\np2 →\n   the message:\n",
                     " differs in the message (only in numbers such as the 12 of n12) and the notes "
                     "(only in numbers such as the 12 of n12)\np3 →\n",
                     "\n4 programs that both sides refuse: 0 with the same refusal, "):
            self.assertIn(text, out)
        self.assertEqual(self.compare(one, two)[0], 2)
        # Equal refusals pass.
        status, out = self.compare(one, one, "--refusals")
        self.assertEqual(status, 0, out)
        self.assertNotIn("\n-- ", out)
        self.assertIn("\n4 programs that both sides refuse: 4 with the same refusal\n", out)

    def test_another_refusal_changes_the_exit_status_only_with_the_option(self):
        one = self.compiler(p0="No answer in num: a", p1="No answer in num: a")
        two = self.compiler(p0="No answer in num: b", p1="val f : Bool", p2="die")
        status, out = self.compare(one, two)
        self.assertEqual(status, 3, out)
        self.assertNotIn("REFUSAL", out)
        # It counts for more than an undecided program, which is still named.
        status, out = self.compare(one, two, "--refusals", "--reuse", self.root / "out1")
        self.assertEqual(status, 4, out)
        self.assertIn("\n1 programs that both sides refuse: 0 with the same refusal, 1 that differ in the message\n", out)
        self.assertIn("1 undecided in the new commit alone", out)
        # Without an answer, nothing shows that the refusals are equal.
        for slow in (self.compiler(p0="die", p1="No answer in num: a"), self.compiler(p0="die", p1="die")):
            self.assertEqual(self.compare(one, slow)[0], 0)
            status, out = self.compare(one, slow, "--refusals")
            self.assertEqual(status, 3, out)
            self.assertIn("-- UNDECIDED", out)
        # A loss counts for more.
        lost = self.compiler(p0="No answer in num: b", p1="No answer in num: a", p2="No answer in num: a")
        status, out = self.compare(one, lost, "--refusals")
        self.assertEqual(status, 1, out)
        self.assertIn("-- REFUSAL", out)

    def test_another_name_in_a_refusal_is_never_hidden(self):
        def refusal(name, line):
            return f'File "p.gadt", line {line}:\nUndefined variable {name}\n'
        numbers = " (only in numbers such as the 12 of n12)"
        for one, other, found in (
                (refusal("u1", 2), refusal("u2", 3), ["the message", "the place"]),
                (refusal("n1", 2), refusal("n2", 3), ["the message" + numbers, "the place"]),
                (refusal("n1", 2), refusal("k1", 2), ["the message"]),
                # One variable became two.
                ("n1 and n1", "n1 and n2", ["the message"]),
                ("one\ntwo\n", "one\n\ntwo\n", ["the order of its lines"])):
            with self.subTest(one=one, other=other):
                self.assertEqual(list(cg.refusal_difference(one, other)), found)
                self.assertEqual(list(cg.refusal_difference(other, one)), found)

    def test_every_line_of_a_refusal_has_a_part(self):
        text = ('File "p.gadt", line 1:\nmessage\n\nmore\nFile "p.gadt", line 2:\nNote: one\ntwo\n'
                'File "p.gadt", line 3:\n{no loc}\nsecond\nNote: three\n\nadvice\nFile "p.gadt", line 4:\n')
        self.assertEqual(cg.parts(text), {
            "message": ["message", "more", "second", "advice"],
            "place": ['File "p.gadt", line 1:', 'File "p.gadt", line 3:', "{no loc}", 'File "p.gadt", line 4:'],
            "notes": ['File "p.gadt", line 2:', "Note: one", "two", "Note: three"]})

    def test_an_export_that_ocamlc_rejects_is_a_loss(self):
        # The excerpt comes from the program, and says nothing about the compiler.
        for excerpt in ("", "1 | let x = missing (* Main: unknown option '-x'. *)\n",
                        "1 | let x = missing (* Checker: z3 stopped responding *)\n"):
            with self.subTest(excerpt=excerpt):
                two = self.compiler(p2=excerpt + 'InvarGenT: Command "ocamlc -w -25 -c p.ml" '
                                                 'exited with code 2')
                status, out = self.compare(self.compiler(), two)
                self.assertEqual(status, 1, out)
                self.assertIn("new: refused: ocamlc rejects the export\n", out)

    def test_a_solver_that_stops_answering_leaves_a_program_undecided(self):
        for message in ("z3 has not answered for 300 s", "z3 stopped responding"):
            with self.subTest(message=message):
                status, out = self.compare(self.compiler(), self.compiler(p2=f"Checker: {message}"))
                self.assertEqual(status, 3, out)
                self.assertIn(f"   new: undecided: Checker: {message}\n", out)
        # z3's resource limit gives a verdict, the same on every run.
        status, out = self.compare(self.compiler(), self.compiler(p2="Checker: [undecided] a goal"))
        self.assertEqual(status, 1, out)
        self.assertIn("   new: refused: Checker: [undecided] a goal\n", out)

    def test_a_time_limit_is_neither_agreement_nor_loss(self):
        status, out = self.compare(self.compiler(), self.compiler(p2="sleep"), "--timeout", 2)
        self.assertEqual(status, 3, out)
        self.assertIn("   new: undecided: no answer in 2 s\n", out)
        self.assertIn("3 with the same type, 0 lost", out)
        self.assert_child_is_dead()

    def test_a_terminated_run_leaves_no_compiler(self):
        self.addCleanup(signal.signal, signal.SIGTERM, signal.getsignal(signal.SIGTERM))
        cg.unwind_on_sigterm()
        slow = self.compiler(p2="sleep")

        def terminate():
            for _ in range(600):
                if list(self.root.glob("out*/child")):
                    break
                time.sleep(0.05)
            os.kill(os.getpid(), signal.SIGTERM)

        thread = threading.Thread(target=terminate)
        thread.start()
        with self.assertRaises(SystemExit):
            self.compare(slow, slow)
        thread.join()
        self.assert_child_is_dead()

    def assert_child_is_dead(self):
        """The process that the compiler started has ended. Its pid would not
        show that, because a container may never reap it."""
        with open(self.root / f"out{self.runs}" / "child", encoding="utf-8") as lock:
            for _ in range(100):
                try:
                    return fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
                except BlockingIOError:
                    time.sleep(0.05)
        self.fail("a process that the compiler started still runs")

    def test_an_undecided_program_is_neither_the_same_nor_lost(self):
        killed = self.compiler(p2="die")
        refuses = self.compiler(p2="No answer in type: a")
        for base, new, side in ((self.compiler(), killed, "new"), (killed, refuses, "base")):
            status, out = self.compare(base, new)
            self.assertEqual(status, 3, out)
            self.assertIn("-- UNDECIDED 7-4/", out)
            self.assertIn(f"   {side}: undecided: killed by signal 9\n", out)
            self.assertIn("3 with the same type, 0 lost", out)
            self.assert_child_is_dead()
        # The base refuses the program, so nothing can be lost.
        status, out = self.compare(refuses, killed)
        self.assertEqual(status, 0, out)
        # A loss counts for more than an undecided program.
        both = self.compiler(p1="die", p2="No answer in type: a")
        status, out = self.compare(self.compiler(), both)
        self.assertEqual(status, 1, out)
        self.assertLess(out.index("-- LOST"), out.index("-- UNDECIDED"))

    def test_a_base_that_refuses_everything_is_an_error(self):
        nothing = self.compiler(**{f"p{i}": "No answer in type: a" for i in range(4)})
        status, out = self.compare(nothing, nothing)
        self.assertEqual(status, 2, out)
        self.assertIn("the base refuses all 4 programs", out)
        # The new commit's side is still told.
        status, out = self.compare(nothing, self.compiler(p2="sleep"), "--timeout", 2)
        self.assertEqual(status, 2, out)
        self.assertRegex(out, r"(?m)^1 undecided in the new commit alone, and the base refuses them "
                              r"\(no answer in 2 s\): 7-4/\d$")
        self.assertIn("the base refuses all 4 programs", out)

    def test_a_base_that_never_answers_is_undecided(self):
        killed = self.compiler(p0="die", p1="die", p2="die", p3="No answer in type: a")
        status, out = self.compare(killed, killed)
        self.assertEqual(status, 3, out)
        self.assertIn("0 lost, 0 with another type, 3 undecided", out)

    def test_an_internal_error_does_not_look_like_a_loss(self):
        commit = self.compiler()
        with mock.patch.object(cg, "compare", side_effect=KeyError("a bug")):
            status, out = self.compare(commit, commit)
        self.assertEqual(status, 2, out)
        self.assertIn("a bug", out)

    def test_a_compiler_that_rejects_an_option_is_an_error(self):
        for message in ("unknown option '-x'.", "-x: expected a positive coefficient bound."):
            with self.subTest(message=message):
                main = MAIN.replace("assert sys.argv", f"sys.exit(sys.argv[0] + {': ' + message + USAGE!r})\nassert sys.argv")
                status, out = self.compare(self.compiler(), self.commit(main))
                self.assertEqual(status, 2, out)
                self.assertIn("rejects the options", out)

    def test_a_commit_that_does_not_build_is_an_error(self):
        commit = self.compiler()
        self.script("bin/dune", "#!/bin/sh\nexit 1\n")
        status, out = self.compare(commit, commit)
        self.assertEqual(status, 2, out)
        self.assertIn(f"{commit} does not build; see ", out)

    def test_a_failing_generator_is_an_error(self):
        commit = self.compiler()
        for text in ("program = 3\n", "", "def program(rnd):\n    return rnd.nothing\n", "import\n",
                     "def program(rnd):\n    pass\n"):
            with self.subTest(text=text):
                self.generator.write_text(text, encoding="utf-8")
                status, out = self.compare(commit, commit)
                self.assertEqual(status, 2, out)
                self.assertIn(f"{self.generator} fails: ", out)

    def test_a_generator_may_have_fewer_programs(self):
        commit = self.compiler()
        with mock.patch.object(cg, "REPEATS", 100):
            status, out = self.compare(commit, commit, seeds=("7/2", "8/9", "07/2"))
        self.assertEqual(status, 0, out)
        self.assertIn("seed 7: 2 programs\nseed 8: 2 programs\nbase: ", out)

    def test_only_changed_and_undecided_programs_run_again(self):
        base = self.compiler(p1="No answer in type: a")
        slow = self.compiler(p2="die")
        self.assertEqual(self.compare(base, slow)[0], 3)
        self.assertEqual(self.ran(), [4, 4])
        first = self.root / f"out{self.runs}"
        before = {path: path.read_bytes() for path in first.rglob("*") if path.is_file()}
        # The same compilers: only the undecided program runs.
        status, out = self.compare(base, slow, "--reuse", first)
        self.assertEqual((status, self.ran()), (3, [0, 1]), out)
        self.assertIn(f"base: 4 of 4 results are reused from {first}\nnew: 3 of 4", out)
        # Another seed draws the same programs.
        self.assertEqual(self.compare(base, slow, "--reuse", first, seeds=("8/4",))[0], 3)
        self.assertEqual(self.ran(), [0, 1])
        # Another compiler: all its programs run.
        lost = self.compiler(p2="No answer in type: a")
        status, out = self.compare(base, lost, "--reuse", first)
        self.assertEqual((status, self.ran()), (1, [0, 4]), out)
        # The run that reused results can be reused.
        self.assertEqual(self.compare(base, lost, "--reuse", self.root / f"out{self.runs}")[0], 1)
        self.assertEqual(self.ran(), [0, 0])
        self.assertEqual(before, {path: path.read_bytes() for path in first.rglob("*") if path.is_file()})
        # `ocamlc` reads this variable.
        with mock.patch.dict(os.environ, {"OCAMLPARAM": "w=+a,_"}):
            self.assertEqual(self.compare(base, lost, "--reuse", first)[0], 1)
        self.assertEqual(self.ran(), [4, 4])
        # Another z3 may give other verdicts.
        self.script("bin/z3", "#!/bin/sh\necho 2.0\n")
        self.assertEqual(self.compare(base, lost, "--reuse", first)[0], 1)
        self.assertEqual(self.ran(), [4, 4])

    def test_equal_compilers_do_not_lend_each_other_a_disputed_result(self):
        # The compiler answers only in the base's directory, as if the new side
        # had run on a busier box. Both have one executable.
        commit = self.commit(MAIN.replace("if answer ==", """if answer == "die in new":
    answer = "die" if "/new-" in os.getcwd() else "val f : Bool"
if answer ==""", 1).replace("ANSWERS", repr({"p2 →": "die in new"})))
        self.assertEqual(self.compare(commit, commit)[0], 3)
        first = self.root / f"out{self.runs}"
        status, out = self.compare(commit, commit, "--reuse", first)
        self.assertEqual((status, self.ran()), (3, [1, 1]), out)

    def test_a_result_of_another_version_of_the_tool_is_not_reused(self):
        # The versions disagree about an answer, as when one of them lost a
        # carriage return.
        base, new = self.compiler(), self.compiler(p9="val f : ()")
        self.assertEqual(self.compare(base, new)[0], 0)
        first = self.root / f"out{self.runs}"
        [path] = first.glob("base-*.results.json")
        record = json.loads(path.read_text(encoding="utf-8"))
        record["results"] = [[*row[:3], "another reading", row[4]] for row in record["results"]]
        inputs = record.pop("inputs")
        del inputs["tool"]
        for tool in ({}, {"tool": ["another digest"]}):
            with self.subTest(tool=tool):
                path.write_text(json.dumps({**record, "inputs": {**inputs, **tool}}), encoding="utf-8")
                status, out = self.compare(base, new, "--reuse", first)
                self.assertEqual((status, self.ran()), (0, [4, 0]), out)

    def test_a_damaged_record_is_not_reused(self):
        commit = self.compiler()
        self.assertEqual(self.compare(commit, commit)[0], 0)
        first = self.root / f"out{self.runs}"
        for record in first.glob("*.results.json"):
            data = json.loads(record.read_text(encoding="utf-8"))
            record.write_text(json.dumps({**data, "results": [["p1 → \n"]]}), encoding="utf-8")
        self.assertEqual(self.compare(commit, commit, "--reuse", first)[0], 0)
        self.assertEqual(self.ran(), [4, 4])

    def test_a_merge_that_no_ref_names_is_compared(self):
        first = self.compiler()
        (self.repo / "sibling").write_text("one", encoding="utf-8")
        master = self.compiler()
        self.git("checkout", "-q", "-b", "topic", first)
        topic = self.compiler(p2="No answer in type: a")
        refs = self.git("for-each-ref")
        status, out = self.compare(master, topic, "--merge", master)
        self.assertEqual(status, 1, out)
        self.assertIn(f" Merge {master} into {topic}\n", out)
        self.assertNotIn("does not contain the base", out)
        self.assertEqual(len(list(self.root.glob("out1/new-*/sibling"))), 1)
        self.assertEqual(self.git("for-each-ref"), refs)
        # A conflict is an error, and says nothing about the programs.
        other = self.compiler(p1="No answer in type: a")
        self.git("checkout", "-q", first)
        status, out = self.compare(master, self.compiler(p3="val f : ()"), "--merge", other)
        self.assertEqual(status, 2, out)
        self.assertIn("conflicts in Main", out)

    def test_limits_that_stop_everything_are_refused(self):
        for options in (("--jobs", "0"), ("--jobs", "-1"), ("--timeout", "0"), ("--timeout", "nan")):
            with self.subTest(options=options), contextlib.redirect_stderr(io.StringIO()) as err:
                with self.assertRaises(SystemExit) as exit_:
                    cg.main(["base", "new", str(self.root / "out"), "7/4", *options])
                self.assertEqual(exit_.exception.code, 2)
                self.assertIn("not a positive number of", err.getvalue())
                self.assertFalse((self.root / "out").exists())

    def test_the_builds_are_dropped_and_the_results_can_be_reused(self):
        base, slow = self.compiler(), self.compiler(p2="die")
        # The option is off by default.
        self.assertEqual(self.compare(base, slow)[0], 3)
        kept = self.root / "out1"
        self.assertEqual(len(list(kept.glob("*/_build"))), 2)
        names = {path.name for path in kept.iterdir()}
        before = {path: path.read_bytes() for path in kept.rglob("*") if path.is_file()}
        status, out = self.compare(base, slow, "--drop-builds", "--reuse", kept)
        self.assertEqual(status, 3, out)
        dropped = self.root / "out2"
        trees = {f"base-{base[:12]}", f"new-{slow[:12]}"}
        self.assertEqual(names - {path.name for path in dropped.iterdir()}, trees | {f"base-{base[:12]}.programs"})
        self.assertTrue(list(dropped.glob("new-*.programs/*/*/p.gadt")))
        self.assertEqual(before, {path: path.read_bytes() for path in kept.rglob("*") if path.is_file()})
        status, out = self.compare(base, slow, "--reuse", dropped)
        self.assertEqual((status, self.ran()), (3, [0, 1]), out)

    def test_an_error_keeps_the_builds(self):
        nothing = self.compiler(**{f"p{i}": "No answer in type: a" for i in range(4)})
        self.assertEqual(self.compare(nothing, nothing, "--drop-builds")[0], 2)
        self.assertEqual(len(list(self.root.glob("out1/*/_build"))), 2)

    def test_a_tree_that_cannot_be_deleted_hides_no_loss(self):
        delete = sweeps.shutil.rmtree

        def denied(path, *args, **options):
            if self.root in Path(path).parents:
                raise PermissionError("denied")
            delete(path, *args, **options)  # Temporary directories of the tool itself.

        with mock.patch.object(sweeps.shutil, "rmtree", denied):
            status, out = self.compare(self.compiler(), self.compiler(p2="No answer in type: a"),
                                       "--drop-builds")
        self.assertEqual(status, 1, out)
        self.assertEqual(out.count("cannot delete "), 2, out)

    def test_every_undecided_program_names_its_side(self):
        base = self.compiler(p0="die", p1="Checker: z3 stopped responding", p3="No answer in type: a")
        new = self.compiler(p1="die", p2="sleep", p3="die")
        status, out = self.compare(base, new, "--timeout", 2)
        self.assertEqual(status, 3, out)
        names = {path.read_text(encoding="utf-8").split()[0]: path.parent.parent.name + "/" + path.parent.name
                 for path in self.root.glob("out1/new-*.programs/*/*/p.gadt")}
        lines = [line for line in out.splitlines() if " undecided " in line and "programs:" not in line]
        self.assertEqual(sorted(lines), sorted([
            f"1 undecided in the base alone (killed by signal 9): {names['p0']}",
            "1 undecided on both sides (base: Checker: z3 stopped responding; new: killed by signal 9): "
            + names["p1"],
            f"1 undecided in the new commit alone (no answer in 2 s): {names['p2']}",
            "1 undecided in the new commit alone, and the base refuses them (killed by signal 9): "
            + names["p3"]]), out)
        self.assertIn("0 with another type, 3 undecided, and 1 that the base refuses", out)
        # Equal reasons are said once.
        killed = self.compiler(p0="die")
        status, out = self.compare(killed, killed)
        self.assertIn("\n1 undecided on both sides (killed by signal 9): 7-4/", out)

    def test_existing_and_missing_directories_are_errors(self):
        commit = self.compiler()
        (self.root / "out1").mkdir()
        self.assertEqual(self.compare(commit, commit)[0], 2)
        self.assertFalse(list((self.root / "out1").iterdir()))
        status, out = self.compare(commit, commit, "--reuse", self.root / "none")
        self.assertEqual(status, 2, out)
        self.assertIn("to reuse", out)

    def test_each_generator_keeps_its_programs(self):
        # A pull request cites programs by generator and SEED/COUNT, so an edit that
        # changes a digest makes those programs unavailable.
        digests = {}
        with contextlib.redirect_stdout(io.StringIO()):
            for path in cg.GENERATOR.parent.glob("*.py"):
                sources = [case.source for case in cg.draw(path, ["1/50"])]
                self.assertEqual(len(set(sources)), 50, path)
                digests[path.name] = hashlib.sha256("".join(sources).encode()).hexdigest()[:16]
        self.assertEqual(digests, {
            "bounds.py": "d339895bb766f931",
            "branch_functions.py": "b8051c113ac6471c",
            "conditionals.py": "49a1a0f32bf2b387",
            "constraints.py": "8336b6b0438be178",
            "fraction_gaps.py": "a96b84b74132fbea",
            "function_chains.py": "fd8855c16e261fe6",
            "guarded_clauses.py": "6318a95b3b86013c",
            "hidden_indices.py": "9412a940bcbbe5d2",
            "levels.py": "3033dfce08540d41",
            "lists.py": "1b7e9f47ca0e37c7",
            "local_bounds.py": "d90206126c0e4d0b",
            "mixed_arms.py": "6d9d4578a886a4ae",
            "open_arms.py": "ae71e0074e5dad53",
            "outer_bounds.py": "63ff12403d767c38",
            "package_conditions.py": "cc65037d86a65c15",
            "packages.py": "da2bc848e086d0de",
            "recs.py": "a645f97daedbdf48",
            "refined_parameters.py": "11dad20d7354af8a",
            "self_calls.py": "3760254acb82e3ea",
            "tuples.py": "e18a5d9ced649d13"})
        for name in digests:
            self.assertIn(f"    {name} ", cg.__doc__)

    def test_the_first_program_of_issue_1395_is_still_drawn(self):
        with contextlib.redirect_stdout(io.StringIO()):
            [case] = cg.draw(cg.GENERATOR, ["3/1"])
        # Its last line differs from the one in the issue.
        self.assertIn("  let a = efunction True -> some True | False -> some True in\n"
                      "  let b = efunction True -> a False | False -> a True in\n", case.source)


class RelateTypesTest(unittest.TestCase):
    """What z3 says of two types. Every pair is also compared the other way round."""

    OPPOSITE = {"wider": "narrower", "narrower": "wider"}

    def check(self, base, new, found, guard, head=""):
        for one, other, wanted in ((base, new, found), (new, base, self.OPPOSITE.get(found, found))):
            with self.subTest(base=one, new=other):
                self.assertEqual(relate_types.relate(f"{head}val f : {one}\n", f"{head}val f : {other}\n"),
                                 relate_types.Relation(wanted, guard))

    def test_guards(self):
        for base, new, found in (
                ("∀n[1 ≤ n]. Integer n → ()", "∀n. Integer n → ()", "wider"),
                ("∀k, n[0 ≤ k + 1 ∧ 1 ≤ n]. T (k, n)", "∀k, n[0 ≤ k + 1]. T (k, n)", "wider"),
                # The names do not count, but the places of the variables do.
                ("∀k, n[k ≤ n]. Integer k → Integer n → ()", "∀i, j[i ≤ j]. Integer i → Integer j → ()", "equivalent"),
                ("∀k, n[k ≤ n]. Integer k → Integer n → ()", "∀k, n[k ≤ n]. Integer n → Integer k → ()", "unrelated"),
                ("∀n[n ≤ 3]. Integer n → ()", "∀n[2 ≤ n]. Integer n → ()", "unrelated"),
                # The variable of a package is another one than that of the parameter.
                ("∀n[1 ≤ n]. Integer n → ∃n.Integer n", "∀n[0 ≤ n]. Integer n → ∃k.Integer k", "wider"),
                # A guard that nothing satisfies loses every use.
                ("∀n[1 ≤ n ∧ n ≤ 0]. Integer n → ()", "∀n[n = 5]. Integer n → ()", "wider"),
                # An integer is no fraction, also in the index of a `Num`.
                ("∀n[1 ≤ n]. Integer n → ()", "∀n[1 ≤ 2 n]. Integer n → ()", "equivalent"),
                ("∀k[1 ≤ k]. Num k → ()", "∀k[1 ≤ 2 k]. Num k → ()", "equivalent"),
                ("∀x[1 ≤ x]. Num x → ()", "∀x[1 ≤ 2 x]. Num x → ()", "wider"),
                ("∀x[(1/2) ≤ x]. Num x → ()", "∀x[1 ≤ 2 x]. Num x → ()", "equivalent"),
                # A hidden integer.
                ("∀i, n[n = (3/2) i]. Integer n → ()", "∀n. Integer n → ()", "wider"),
                ("∀k, x, y[2 y ≤ k ∧ 2 k ≤ x ∧ k + 2 ≤ 0]. Num y → Num x → ()",
                 "∀x, y[2 y ≤ x]. Num y → Num x → ()", "unrelated"),
                ("∀k, n[k ≤ n]. T (k, n)", "∀k, n[k≤max (n, 0)]. T (k, n)", "wider"),
                ("∀k, n[k≤min (n, 0)]. T (k, n)", "∀k, n[k ≤ 0]. T (k, n)", "wider"),
                ("∀k, n[k=max (n, -n)]. T (k, n)", "∀k, n[max (n, -n)≤k]. T (k, n)", "wider"),
                ("∀k, n[max (n, 0)≤k]. T (k, n)", "∀k, n[min (n, 0)≤k]. T (k, n)", "wider")):
            self.check(base, new, found, True)

    def test_whole_types(self):
        for base, new, found in (
                ("∀k, n[1 ≤ n]. Integer k → Integer n → ()", "∀n, a. a → Integer n → ()", "wider"),
                ("Integer 3 → ()", "∀n[n ≤ 3]. Integer n → ()", "wider"),
                ("∀a. a → a → ()", "∀a, b. a → b → ()", "wider"),
                ("∀a. a → a", "∀a, b. a → b", "wider"),
                ("∀n. Integer (2 n) → ()", "∀i, n[n = 2 i]. Integer n → ()", "equivalent"),
                ("∀n. Integer (3 n) → ()", "∀n. Integer (2 n) → ()", "unrelated"),
                ("∀k. Num k → ()", "∀x. Num x → ()", "wider"),
                ("∀k, x[k + 2 ≤ 0 ∧ 2 k ≤ x]. Num ((1/2) k) → Num x → ()",
                 "∀k, x, y[2 y ≤ k ∧ 2 k ≤ x ∧ k + 2 ≤ 0]. Num y → Num x → ()", "wider"),
                ("∀a. List a → ()", "∀a. Array a → ()", "unrelated"),
                ("Bool → ()", "∀a. a → a", "unrelated"),
                # A bound on a result promises more, where one on a parameter asks for more.
                ("Bool → ∃n[0 ≤ n].Integer n", "Bool → ∃n[1 ≤ n].Integer n", "wider"),
                ("∀n. Integer n → ∃k[k ≤ n].Integer k", "∀n. Integer n → ∃k[k + 1 ≤ n].Integer k", "wider"),
                ("∀n[1 ≤ n]. Integer n → ∃k[1 ≤ k].Integer k", "∀n. Integer n → ∃k[0 ≤ k].Integer k", "unrelated"),
                ("∀a. a → ∃b.b", "∀a. a → ∃.a", "wider"),
                ("Bool → ∃n.Integer n", "Bool → Integer 3", "unrelated"),
                # The caller chooses the one variable, and the function the other.
                ("∀n. Bool → ∃.Integer n", "Bool → ∃n.Integer n", "narrower")):
            self.check(base, new, found, False)

    def test_a_variable_has_one_sort(self):
        for base, new, found, guard in (
                ("Array (Bool, 0) → ()", "∀o. Array (Bool, o) → ()", "unrelated", False),
                ("∀o. Array (Bool, o) → ()", "∀e. Array (Bool, e) → ()", "unrelated", False),
                ("∀a. Array (Bool, a) → ()", "∀o. Array (Bool, o) → ()", "unrelated", False),
                ("∀a. Array (Bool, a) → ()", "∀n. Array (Bool, n) → ()", "unrelated", False),
                ("Lev Low → ()", "Lev High → ()", "unrelated", False),
                ("∀n[1 ≤ n]. T (Low, n) → ()", "∀n. T (Low, n) → ()", "wider", True),
                # A parameter and what has arguments are types.
                ("Bool → ()", "∀a. a → ()", "wider", False),
                ("List (List Bool) → ()", "∀a. List a → ()", "wider", False),
                ("∀o, n[1 ≤ n]. T (o, n) → ()", "∀p, n. T (p, n) → ()", "wider", True),
                ("Bool → ∃o.Lev o", "Bool → ∃p.Lev p", "equivalent", True),
                ("Bool → ∃o.Array (Bool, o)", "Bool → ∃e.Array (Bool, e)", "unrelated", False)):
            self.check(base, new, found, guard)

    def test_the_sort_of_a_name_is_not_read_from_the_interface(self):
        reason = "the sort of {} as an argument is not known"
        for head, base, new, name in (
                ("order Low\nlattice Low'\n", "Array (Bool, Low) → ()", "∀e. Array (Bool, e) → ()", "Low"),
                ("order Low\n", "Lev Low → ()", "∀o. Lev o → ()", "Low"),
                ("order Low\n", "Array (Bool, Low) → ()", "∀a. Array (Bool, a) → ()", "Low"),
                ("", "List Bool → ()", "∀a. List a → ()", "Bool"),
                ("", "Bool → List Bool → ()", "∀a. a → List a → ()", "Bool"),
                ("", "List Bool → Bool → ()", "∀a. List a → a → ()", "Bool"),
                ("order Low\n", "Bool → ∃o.Lev o", "Bool → ∃.Lev Low", "Low")):
            for one, other in ((base, new), (new, base)):
                with self.subTest(base=one, new=other):
                    relation = relate_types.relate(f"{head}val f : {one}\n", f"{head}val f : {other}\n")
                    self.assertEqual((relation.found, relation.reasons[0]), ("undecided", reason.format(name)))
        # A comment is no declaration, and a parameter is a type.
        self.check("Bool → Bool", "∀a. a → a", "wider", False, "(**\norder Bool\n*)\n")

    def test_what_is_not_read_is_undecided(self):
        for base, new, guard, reason in (
                ("∀o[o ≤ Mid]. Lev o → ()", "∀o. Lev o → ()", True, "'o' in an index or a guard is not read"),
                ("∀k, n[k*n ≤ 1]. T (k, n)", "∀k, n. T (k, n)", True, "a product of variables is not read"),
                ("(∃n.Integer n) → ()", "(∃n[0 ≤ n].Integer n) → ()", False,
                 "a package inside a parameter or a constructor is not compared"),
                ("∀n[1 < n]. Integer n → ()", "∀n. Integer n → ()", True, "'<' in a type is not read"),
                ("∀n. Integer m → ()", "∀n. Integer n → ()", False, "'m' in a type is not read")):
            with self.subTest(base=base):
                for one, other in ((base, new), (new, base)):
                    relation = relate_types.relate(f"val f : {one}", f"val f : {other}")
                    self.assertEqual(relation, relate_types.Relation("undecided", guard, (reason,)))

    def test_an_interface_with_several_values(self):
        weak, strong = "val {} : ∀n[0 ≤ n].\n  Integer n → ()\n", "val {} : ∀n[1 ≤ n].\n  Integer n → ()\n"
        other, product = "val {} : ∀a. a → ()\n", "val {} : ∀k, n[k*n ≤ 1]. T (k, n)\n"
        head = "external val g : Bool\n\ndatatype T : int * int\n"
        for base, new, found, guard in (
                (strong + strong, strong + weak, "wider", True), (strong + weak, weak + strong, "unrelated", True),
                (strong + strong, weak + other, "wider", False), (weak + strong, strong + other, "unrelated", False)):
            with self.subTest(base=base, new=new):
                texts = [head + text.replace("{}", "f", 1).replace("{}", "h", 1) for text in (base, new)]
                self.assertEqual(relate_types.relate(*texts), relate_types.Relation(found, guard))
        # A certain loss is told although the other value is undecided.
        relation = relate_types.relate(weak.format("f") + product.format("h"),
                                       strong.format("f") + product.format("h").replace("1", "2"))
        self.assertEqual(relation, relate_types.Relation("undecided", True, (
            "a product of variables is not read", "some use of the base's type is none of the new one")))
        for base, new in ((head + weak.format("f"), weak.format("f")), (weak.format("f"), weak.format("h")),
                          (head + weak.format("f"), head.replace("Bool", "()") + weak.format("f"))):
            self.assertEqual(relate_types.relate(base, new).reasons,
                             ("the interfaces differ in more than the types of `val` items",))


if __name__ == "__main__":
    unittest.main()

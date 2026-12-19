"""Small checker transcripts with known outcomes. No solver installation required."""

from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest import mock

from checker_solvers import check, compare, transcript


def query(steps):
    return f"(push 1)\n(assert true)\n{steps}\n(pop 1)\n"


SAT = query("(check-sat)\n; -> sat")
UNSAT = query("(check-sat)\n; -> unsat")
TIMEOUT = query("(check-sat)\n; -> timeout")
UNKNOWN = query("(check-sat)\n; -> unknown\n(get-info :reason-unknown)\n; -> (:reason-unknown incomplete)")


class CheckerSolvers(unittest.TestCase):
    def test_checked_run_requires_one_summary(self):
        legacy = "Checker: 7 obligations, 1 solver queries, 0.004s\n"
        current = legacy.replace("queries,", "queries (0 quantified),")

        def compile_fixture(cmd, *, cwd, **kwargs):
            (cwd / "p.gadti").touch()
            (cwd / "queries").write_text(UNSAT)
            return subprocess.CompletedProcess(cmd, 0, output, "")

        with mock.patch("checker_solvers.subprocess.run", side_effect=compile_fixture):
            for output in (legacy, current):
                with self.subTest(output=output), tempfile.TemporaryDirectory() as work:
                    self.assertEqual(check(Path(work), "p", "", b"", "z3 -in", None),
                                     ("accepted", transcript(UNSAT)))
            output = legacy * 2
            with tempfile.TemporaryDirectory() as work, self.assertRaisesRegex(
                    RuntimeError, "expected one checker timing summary, found 2"):
                check(Path(work), "p", "", b"", "z3 -in", None)

    def test_opposite_decisions(self):
        counts, detail = compare(transcript(SAT + UNSAT), transcript(SAT + SAT))
        self.assertEqual(counts, {"sat": 1, "disagree": 1})
        self.assertEqual(detail, "2: unsat / sat")

    def test_limits(self):
        counts, detail = compare(transcript(SAT + UNKNOWN + TIMEOUT),
                                 transcript(TIMEOUT + UNSAT + UNKNOWN))
        self.assertEqual(counts, {"z3_only": 1, "cvc5_only": 1, "neither": 1})
        self.assertIn("1: sat / timeout", detail)
        self.assertIn("2: unknown ((:reason-unknown incomplete)) / unsat", detail)

    def test_portfolio(self):
        retry = UNKNOWN.replace("(pop 1)", "(check-sat-using qe)\n; -> unsat\n(pop 1)")
        self.assertEqual(compare(transcript(retry), transcript(UNSAT)), ({"unsat": 1}, ""))

    def test_changed_context(self):
        left = "(declare-const x Int)\n" + SAT
        for right in (left.replace("Int", "Real"), left.replace("true", "false"), left + SAT):
            with self.assertRaisesRegex(ValueError, "different SMT contexts"):
                compare(transcript(left), transcript(right))

    def test_interrupted(self):
        for log in (SAT.replace("; -> sat", ""), SAT.replace("(pop 1)", ""),
                    SAT.replace("; -> sat", "; diagnosis deadline expired")):
            with self.assertRaises(ValueError):
                transcript(log)


if __name__ == "__main__":
    unittest.main()

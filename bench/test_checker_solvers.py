"""Small checker transcripts with known outcomes. No solver installation required."""

import unittest

from checker_solvers import compare, transcript


def query(steps):
    return f"(push 1)\n(assert true)\n{steps}\n(pop 1)\n"


SAT = query("(check-sat)\n; -> sat")
UNSAT = query("(check-sat)\n; -> unsat")
TIMEOUT = query("(check-sat)\n; -> timeout")
UNKNOWN = query("(check-sat)\n; -> unknown\n(get-info :reason-unknown)\n; -> (:reason-unknown incomplete)")


class CheckerSolvers(unittest.TestCase):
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

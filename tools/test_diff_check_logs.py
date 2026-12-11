#!/usr/bin/env python3
"""Unit tests for tools/diff_check_logs.py."""

import contextlib
import io
import os
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

TOOLS_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, TOOLS_DIR)

import diff_check_logs as dcl  # noqa: E402


LOG_A = """(reset)
(set-option :timeout 10000)
(echo "ready")
; -> ready
(declare-const n Int)
(push 1)
(assert (>= n 0))
(check-sat)
; -> unsat
(pop 1)
(push 1)
(assert (not (> n 0)))
(check-sat-using (then qsat smt))
; -> unknown
(get-info :reason-unknown)
; -> (:reason-unknown "max. resource limit exceeded")
(check-sat-using (then qe smt))
; -> unsat
(pop 1)
(reset)
(echo "ready")
; -> ready
(push 1)
(assert (= n 1))
(check-sat)
; -> sat
(pop 1)
"""


class DiffCheckLogsTest(unittest.TestCase):
    def test_identical_logs_match(self):
        left = dcl.parse_transcript(LOG_A.splitlines(), path="a.smt2")
        right = dcl.parse_transcript(LOG_A.splitlines(), path="b.smt2")
        self.assertEqual(len(left), 2)
        self.assertEqual(len(left[0].obligations), 2)
        self.assertEqual(len(left[1].obligations), 1)
        self.assertEqual(dcl.compare_sessions(left, right), [])

    def test_detects_answer_difference_and_shows_assert(self):
        log_b = LOG_A.replace("; -> sat\n", "; -> unsat\n")
        left = dcl.parse_transcript(LOG_A.splitlines(), path="a.smt2")
        right = dcl.parse_transcript(log_b.splitlines(), path="b.smt2")
        diffs = dcl.compare_sessions(left, right, left_label="a.smt2", right_label="b.smt2")
        self.assertEqual(len(diffs), 1)
        self.assertIn("session 2 obligation 1:", diffs[0])
        self.assertIn("sat [(check-sat)]", diffs[0])
        self.assertIn("unsat [(check-sat)]", diffs[0])
        self.assertIn("(assert (= n 1))", diffs[0])

    def test_portfolio_steps_and_compare_commands(self):
        # Same final answer (unsat), different intermediate portfolio step / command.
        log_b = LOG_A.replace(
            "(check-sat-using (then qsat smt))\n"
            "; -> unknown\n"
            "(get-info :reason-unknown)\n"
            '; -> (:reason-unknown "max. resource limit exceeded")\n'
            "(check-sat-using (then qe smt))\n"
            "; -> unsat\n",
            "(check-sat)\n; -> unsat\n",
        )
        left = dcl.parse_transcript(LOG_A.splitlines(), path="a.smt2")
        right = dcl.parse_transcript(log_b.splitlines(), path="b.smt2")
        self.assertEqual(dcl.compare_sessions(left, right), [])
        step_diffs = dcl.compare_sessions(left, right, all_steps=True)
        self.assertEqual(len(step_diffs), 1)
        self.assertIn("session 1 obligation 2:", step_diffs[0])
        cmd_diffs = dcl.compare_sessions(left, right, compare_commands=True)
        self.assertEqual(len(cmd_diffs), 1)
        self.assertIn("session 1 obligation 2:", cmd_diffs[0])
        self.assertIn("(check-sat-using (then qsat smt))", cmd_diffs[0])
        self.assertIn("(check-sat-using (then qe smt))", cmd_diffs[0])

        # Differing earlier step command with identical final step command and answer.
        log_c = LOG_A.replace(
            "(check-sat-using (then qsat smt))",
            "(check-sat-using (then default smt))",
        )
        right_c = dcl.parse_transcript(log_c.splitlines(), path="c.smt2")
        earlier_cmd_diffs = dcl.compare_sessions(left, right_c, compare_commands=True)
        self.assertEqual(len(earlier_cmd_diffs), 1)
        self.assertIn("(check-sat-using (then qsat smt))", earlier_cmd_diffs[0])
        self.assertIn("(check-sat-using (then default smt))", earlier_cmd_diffs[0])

    def test_session_startup_diagnostics_are_compared(self):
        fail_a = '(reset)\n(echo "ready")\n; diagnostic: (error "unknown option")\n'
        fail_b = '(reset)\n(echo "ready")\n; diagnostic: (error "bad timeout")\n'
        ok = '(reset)\n(echo "ready")\n; -> ready\n'
        s_a = dcl.parse_transcript(fail_a.splitlines(), path="a.smt2")
        s_b = dcl.parse_transcript(fail_b.splitlines(), path="b.smt2")
        s_ok = dcl.parse_transcript(ok.splitlines(), path="ok.smt2")
        diffs_ab = dcl.compare_sessions(s_a, s_b, left_label="a.smt2", right_label="b.smt2")
        self.assertEqual(len(diffs_ab), 1)
        self.assertIn("session 1 diagnostics:", diffs_ab[0])
        self.assertIn('(error "unknown option")', diffs_ab[0])
        self.assertIn('(error "bad timeout")', diffs_ab[0])
        diffs_a_ok = dcl.compare_sessions(s_a, s_ok, left_label="a.smt2", right_label="ok.smt2")
        self.assertEqual(len(diffs_a_ok), 1)
        self.assertIn("<none>", diffs_a_ok[0])
        self.assertEqual(dcl.compare_sessions(s_a, s_a), [])

    def test_unknown_reason_and_ignore_reason(self):
        base = "(reset)\n(push 1)\n(assert true)\n(check-sat)\n; -> unknown\n(get-info :reason-unknown)\n"
        left = dcl.parse_transcript((base + '; -> (:reason-unknown "timeout")\n(pop 1)\n').splitlines())
        right = dcl.parse_transcript((base + '; -> (:reason-unknown "canceled")\n(pop 1)\n').splitlines())
        self.assertEqual(len(dcl.compare_sessions(left, right)), 1)
        self.assertEqual(dcl.compare_sessions(left, right, include_reason=False), [])

    def test_diagnostic_and_missing_answer_and_counts(self):
        diag_log = "(reset)\n(push 1)\n(assert true)\n(check-sat)\n; diagnostic: (error \"boom\")\n(pop 1)\n"
        trunc_log = "(reset)\n(push 1)\n(assert true)\n(check-sat)\n(pop 1)\n(push 1)\n(assert false)\n(check-sat)\n; -> unsat\n(pop 1)\n"
        left = dcl.parse_transcript(diag_log.splitlines(), path="diag.smt2")
        right = dcl.parse_transcript(trunc_log.splitlines(), path="trunc.smt2")
        diffs = dcl.compare_sessions(left, right, left_label="diag", right_label="trunc")
        self.assertEqual(len(diffs), 2)
        self.assertIn('diagnostic: (error "boom")', diffs[0])
        self.assertIn("<no answer>", diffs[0])
        self.assertIn("session 1 obligation 2: missing in diag", diffs[1])

    def test_nested_push_stays_in_single_obligation(self):
        nested = """(reset)
(push 1)
(assert true)
(push 1)
(assert (= 1 1))
(pop 1)
(check-sat)
; -> sat
(pop 1)
"""
        sessions = dcl.parse_transcript(nested.splitlines())
        self.assertEqual(len(sessions), 1)
        self.assertEqual(len(sessions[0].obligations), 1)
        self.assertEqual(sessions[0].obligations[0].final_verdict(), "sat")

    def test_malformed_scopes_fail_closed(self):
        for bad in [
            "(reset)\n(pop 1)\n",
            "(reset)\n(push 1)\n(reset)\n",
            "(reset)\n(push 1)\n(check-sat)\n; -> unsat\n",
        ]:
            with self.subTest(bad=bad):
                with self.assertRaises(ValueError):
                    dcl.parse_transcript(bad.splitlines(), path="bad.smt2")

    def test_cli_exit_codes(self):
        with tempfile.TemporaryDirectory(prefix="invargent-diff-check-logs-") as work:
            a = os.path.join(work, "a.smt2")
            b = os.path.join(work, "b.smt2")
            bad = os.path.join(work, "bad.smt2")
            with open(a, "w", encoding="utf-8") as f:
                f.write(LOG_A)
            with open(b, "w", encoding="utf-8") as f:
                f.write(LOG_A.replace("; -> sat\n", "; -> unsat\n"))
            with open(bad, "w", encoding="utf-8") as f:
                f.write("(reset)\n(push 1)\n")

            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                rc_same = dcl.main([a, a])
            self.assertEqual(rc_same, 0)
            self.assertIn("All 3 obligation(s) across 2 session(s) match.", out.getvalue())

            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                rc_diff = dcl.main([a, b])
            self.assertEqual(rc_diff, 1)
            self.assertIn("1 difference(s)", out.getvalue())

            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                rc_bad = dcl.main([a, bad])
            self.assertEqual(rc_bad, 2)
            self.assertIn("unclosed (push)", err.getvalue())


if __name__ == "__main__":
    unittest.main()

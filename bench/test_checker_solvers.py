"""Small checker transcripts with known outcomes. No solver installation required."""

import io
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest import mock

from checker_solvers import check, compare, main, transcript
from evaluate import one_search, read_csv_with_header, select_programs


def query(steps):
    return f"(push 1)\n(assert true)\n{steps}\n(pop 1)\n"


SAT = query("(check-sat)\n; -> sat")
UNSAT = query("(check-sat)\n; -> unsat")
TIMEOUT = query("(check-sat)\n; -> timeout")
UNKNOWN = query("(check-sat)\n; -> unknown\n(get-info :reason-unknown)\n; -> (:reason-unknown incomplete)")
PORTFOLIO_RETRY = UNKNOWN.replace("(pop 1)", "(check-sat-using qe)\n; -> unsat\n(pop 1)")


def checked_compile(output):
    """Stand in for a checked compile that prints `output` and logs one unsat query."""
    def run(cmd, *, cwd, **kwargs):
        (cwd / "p.gadti").touch()
        (cwd / "queries").write_text(UNSAT)
        return subprocess.CompletedProcess(cmd, 0, output, "")
    return run


class CheckerSolvers(unittest.TestCase):
    def test_checked_run_requires_one_summary(self):
        legacy = "Checker: 7 obligations, 1 solver queries, 0.004s\n"
        current = legacy.replace("queries,", "queries (0 quantified),")
        for output in (legacy, current):
            with (self.subTest(output=output),
                  mock.patch("checker_solvers.subprocess.run", side_effect=checked_compile(output)),
                  tempfile.TemporaryDirectory() as work):
                self.assertEqual(check(Path(work), "p", "", b"", "z3 -in", None),
                                 ("accepted", transcript(UNSAT)))
        with (mock.patch("checker_solvers.subprocess.run", side_effect=checked_compile(legacy * 2)),
              tempfile.TemporaryDirectory() as work,
              self.assertRaisesRegex(RuntimeError, "expected one checker timing summary, found 2")):
            check(Path(work), "p", "", b"", "z3 -in", None)

    def test_quantified_summary_counts_every_query(self):
        # The quantified count is a subset of the queries, so a summary of two
        # queries needs two answers in the transcript even when one is quantified.
        output = "Checker: 7 obligations, 2 solver queries (1 quantified), 0.004s\n"
        with (mock.patch("checker_solvers.subprocess.run", side_effect=checked_compile(output)),
              tempfile.TemporaryDirectory() as work,
              self.assertRaisesRegex(ValueError, "^p/z3 -in: transcript and checker query counts differ$")):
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
        self.assertEqual(compare(transcript(PORTFOLIO_RETRY), transcript(UNSAT)), ({"unsat": 1}, ""))

    def test_changed_context(self):
        left = "(declare-const x Int)\n" + SAT
        for right in (left.replace("Int", "Real"), left.replace("true", "false"), left + SAT):
            with self.assertRaisesRegex(ValueError, "different SMT contexts"):
                compare(transcript(left), transcript(right))

    def test_divergence_before_first_query(self):
        with self.assertRaises(ValueError) as error:
            compare(transcript(SAT), transcript(UNKNOWN.replace("true", "false")))
        self.assertEqual(str(error.exception).splitlines()[1:], [
            "no matched query", "first differing command 2",
            "  z3    (assert true)", "  cvc5  (assert false)"])

    def test_divergence_does_not_pair_later_answers(self):
        with self.assertRaises(ValueError) as error:
            compare(transcript(SAT + TIMEOUT), transcript(SAT + UNSAT.replace("true", "false")))
        self.assertEqual(str(error.exception).splitlines()[1:], [
            "last matched query 1 (sat)  z3=sat  cvc5=sat",
            "first differing command 6", "  z3    (assert true)", "  cvc5  (assert false)"])

    def test_extra_query(self):
        with self.assertRaises(ValueError) as error:
            compare(transcript(TIMEOUT + SAT), transcript(UNSAT))
        self.assertEqual(str(error.exception).splitlines()[1:], [
            "last matched query 1 (cvc5_only)  z3=timeout  cvc5=unsat",
            "first differing command 5", "  z3    (push 1)", "  cvc5  <end of stream>"])

    def test_failures_refuse_the_table_but_not_the_other_programs(self):
        def run(work, name, flags, source, solver, args):
            log = SAT
            if name == "early" and solver != "z3 -in":
                log = UNSAT.replace("true", "false")
            if name == "slow":
                raise RuntimeError(f"slow/{solver} did not finish in 600 s")
            if name == "later":
                log += PORTFOLIO_RETRY if solver == "z3 -in" else UNKNOWN + SAT
            return "accepted", transcript(log)

        with (tempfile.TemporaryDirectory() as scratch,
              mock.patch("sys.argv", ["checker_solvers.py", scratch]),
              mock.patch("sys.stdout", new_callable=io.StringIO) as out,
              mock.patch("sys.stderr", new_callable=io.StringIO) as err,
              mock.patch("checker_solvers.ev") as ev,
              mock.patch("checker_solvers.check", side_effect=run)):
            ev.load_programs.return_value = [
                (name, "", "", "", "") for name in ("early", "ok", "slow", "later", "last")]
            ev.one_search = one_search
            ev.select_programs = select_programs
            ev.read_fixture.return_value = b"", "digest"
            ev.toolchain.return_value = []
            ev.first_line.return_value = ev.format_checker_limit.return_value = ""
            with self.assertRaises(SystemExit) as exit_status:
                main()
            self.assertEqual(exit_status.exception.code, 1)
            self.assertEqual(out.getvalue(), "")
            incomplete, = Path(scratch).glob("*.csv")
            self.assertRegex(incomplete.name, "^INCOMPLETE-")
            header, _, rows = read_csv_with_header(incomplete)
            self.assertIn("programs: 2 of 5", header)
            finished = dict(z3="accepted", cvc5="accepted", sat="1", unsat="0", disagree="0",
                            z3_only="0", cvc5_only="0", neither="0", exceptions="", flags="",
                            fixture_sha256="digest")
            self.assertEqual(rows, [{"program": name, **finished} for name in ("ok", "last")])
            self.assertEqual(err.getvalue().splitlines(), [
                "early: different SMT contexts or query sequences",
                "no matched query",
                "first differing command 2", "  z3    (assert true)", "  cvc5  (assert false)",
                "slow/z3 -in did not finish in 600 s",
                "later: different SMT contexts or query sequences",
                "last matched query 2 (z3_only)  z3=unsat  cvc5=unknown ((:reason-unknown incomplete))",
                "first differing command 9", "  z3    <end of stream>", "  cvc5  (push 1)",
                "No table: 3 of 5 programs failed: early, slow, later",
                f"Finished rows: {incomplete}"])

    def test_auto_row_runs_the_winning_settings(self):
        with (tempfile.TemporaryDirectory() as scratch,
              mock.patch("sys.argv", ["checker_solvers.py", scratch]),
              mock.patch("sys.stdout", new_callable=io.StringIO),
              mock.patch("checker_solvers.ev") as ev,
              mock.patch("checker_solvers.check",
                         return_value=("accepted", transcript(SAT))) as run):
            ev.load_programs.return_value = [["capped_pair", "sprint", "-auto", "", ""]]
            ev.one_search = one_search
            ev.select_programs = select_programs
            ev.read_fixture.return_value = b"", "digest"
            ev.toolchain.return_value = []
            main()
        self.assertEqual({call.args[2] for call in run.call_args_list}, {"-iterations_timeout 24"})

    def test_a_selection_is_not_a_full_table(self):
        def table(*names):
            with (tempfile.TemporaryDirectory() as scratch,
                  mock.patch("sys.argv", ["checker_solvers.py", scratch, *names]),
                  mock.patch("sys.stdout", new_callable=io.StringIO) as out,
                  mock.patch("sys.stderr", new_callable=io.StringIO) as err,
                  mock.patch("checker_solvers.ev") as ev,
                  mock.patch("checker_solvers.check",
                             return_value=("accepted", transcript(SAT)))):
                ev.load_programs.return_value = [(name, "", "", "", "") for name in ("p", "q")]
                ev.one_search = one_search
                ev.select_programs = select_programs
                ev.read_fixture.return_value = b"", "digest"
                ev.toolchain.return_value = []
                try:
                    main()
                except SystemExit:
                    return err.getvalue()
                return out.getvalue()

        both, one = table(), table("q")
        self.assertIn("# programs: 2\n", both)
        self.assertIn("\np,", both)
        # gen_numbers.solver_agreement requires the bare number of rows.
        self.assertIn("# programs: 1 of 2\n", one)
        self.assertNotIn("\np,", one)
        self.assertIn("\nq,", one)
        self.assertIn("unknown program(s): 'r'", table("r"))

    def test_interrupted(self):
        for log in (SAT.replace("; -> sat", ""), SAT.replace("(pop 1)", ""),
                    SAT.replace("; -> sat", "; diagnosis deadline expired")):
            with self.assertRaises(ValueError):
                transcript(log)


if __name__ == "__main__":
    unittest.main()

"""Replay small logs in Z3, and run the driver with a stand-in for the compiler."""

import csv
import hashlib
import io
from pathlib import Path
import tempfile
import unittest
from unittest import mock

import evaluate as ev
import query_times


LIMIT = "checker -check_timeout 60000 (60 s)"
HEADER = ("# invargent: {}\n# ocaml: 5.5.1\n# z3: Z3 version 5.4.1 - 64 bit\n"
          "# limits: InvarGenT 180 s per program, {}\n".format("a" * 40, LIMIT))
SOURCE = b"let f = 1\n"
SIGNATURE = "val f : Int\n"
LOG = """(set-logic ALL)
(echo "ready")
; -> ready
(declare-const x Real)
(push 1)
(assert (< x x))
(check-sat)
; -> unsat
(pop 1)
(push 1)
(assert (exists ((y Real)) (< x y)))
(check-sat)
; -> sat
(pop 1)
"""


class QueryTimes(unittest.TestCase):
    def test_replay(self):
        times = query_times.replay(LOG)
        self.assertEqual(len(times), 2)
        self.assertTrue(all(ms > 0 for ms in times), times)
        with self.assertRaisesRegex(ValueError, "answered 'unsat' after '; -> sat'"):
            query_times.replay(LOG.replace("unsat", "sat"))

    def run_driver(self, *, header=HEADER, compiled=0, queries="2", quantified="1", **changes):
        """Return exit status, stdout, stderr and the programs that ran. `changes` edits
        the rows of results.csv."""
        ran = []

        def run(cmd, timeout, *, cwd):
            self.assertIn("-full_annot", cmd)
            self.assertNotIn("-horn", cmd)
            ran.append(cwd.name)
            (cwd / "log.smt2").write_text(LOG)
            (cwd / f"{cwd.name}.gadti").write_text(SIGNATURE)
            return compiled, (f"Checker: 7 obligations, {queries} solver queries "
                              f"({quantified} quantified), 0.004s\n"), 1.0

        row = {"obligations": "7", "fixture_sha256": hashlib.sha256(SOURCE).hexdigest(),
               "signature_sha256": ev.signature_sha256(ev.normalize(SIGNATURE)), **changes}
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "source"
            (source / "examples").mkdir(parents=True)
            for name in ("a", "b"):
                (source / f"examples/{name}.gadt").write_bytes(SOURCE)
            results = Path(tmp) / "results.csv"
            results.write_text(header + ",".join(
                ("program", "invargent", "checker_time", "flags", *row)) + "\n" + "".join(
                ",".join((name, verdict, seconds, "-full_annot", *row.values())) + "\n" for name, verdict, seconds in (
                    ("short", "accepts", "0.100"), ("b", "accepts", "2.000"),
                    ("refused", "rejects", ""), ("a", "accepts", "10.000"))))
            with (mock.patch.object(query_times, "RESULTS", results),
                  mock.patch.object(query_times, "build", return_value=(source, "invargent")),
                  mock.patch.object(ev, "run", side_effect=run),
                  mock.patch.object(query_times, "replay", side_effect=(
                      [n, 2.0 * n] for n in (5.0, 1.0, 3.0, 9.0, 2.0) * 2)),
                  mock.patch.object(ev, "first_line", side_effect=lambda cmd: (
                      "5.5.1" if cmd[0] == "ocamlopt" else "Z3 version 5.4.1 - 64 bit")),
                  mock.patch.object(ev, "toolchain", side_effect=lambda **kw: [
                      "invargent: " + kw["revision"]]),
                  mock.patch("sys.argv", ["query_times.py", tmp]),
                  mock.patch("sys.stdout", new_callable=io.StringIO) as out,
                  mock.patch("sys.stderr", new_callable=io.StringIO) as err):
                status = 0
                try:
                    query_times.main()
                except SystemExit as stop:
                    status = stop.code
                return status, out.getvalue(), err.getvalue(), ran

    def test_table(self):
        status, out, err, ran = self.run_driver()
        self.assertEqual((status, err, ran), (0, "", ["a", "b"]))
        lines = out.splitlines()
        self.assertIn("# invargent: " + "a" * 40, lines)
        self.assertIn("# programs: 2", lines)
        self.assertIn("# limits: " + LIMIT, lines)
        rows = list(csv.reader(line for line in lines if not line.startswith("#")))
        self.assertEqual(rows[1:], [[name, "2", "1", "3.0 6.0", "-full_annot",
                                     hashlib.sha256(SOURCE).hexdigest()]
                                    for name in ("a", "b")])

    def test_another_checker_limit_is_refused(self):
        with self.assertRaisesRegex(ValueError, "checker limit: recorded .*30000 .*found .*60000 "):
            self.run_driver(header=HEADER.replace("60000 (60 s)", "30000 (30 s)"))

    def test_a_run_that_differs_is_refused(self):
        for changes, message in (
                ({"queries": "3"}, "queries: recorded (3, 1), found (2, 1)"),
                ({"quantified": "0"}, "queries: recorded (2, 0), found (2, 1)"),
                ({"obligations": "8"}, "obligations: recorded 8, found 7"),
                ({"fixture_sha256": "0"}, "fixture: recorded 0"),
                ({"signature_sha256": "0"}, "signature: recorded 0"),
                ({"compiled": 2}, "accepted in results.csv, but exit 2")):
            with self.subTest(message=message):
                status, out, err, _ = self.run_driver(**changes)
                self.assertEqual((status, out), (1, ""))
                self.assertIn("No table: a: ", err)
                self.assertIn(message, err)


if __name__ == "__main__":
    unittest.main()

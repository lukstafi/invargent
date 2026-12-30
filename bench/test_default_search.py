"""Run the driver on a small results.csv with a stand-in for the compiler."""

import csv
import hashlib
import io
from pathlib import Path
import tempfile
import unittest
from unittest import mock

import default_search
import evaluate as ev


REVISION = "a" * 40
HEADER = (f"# invargent: {REVISION}\n# ocaml: 5.5.1\n# z3: Z3 version 5.4.1 - 64 bit\n"
          "# limits: InvarGenT 7 s per program, checker -check_timeout 60000 (60 s)\n")
SOURCE = b"let f = 1\n"
DIGEST = hashlib.sha256(SOURCE).hexdigest()
FAILED = 'File "p.gadt", line 1, characters 0-3:\nNo answer in type: too hard\n'


class DefaultSearch(unittest.TestCase):
    def run_driver(self, outputs, **changes):
        """Return exit status, stdout, stderr and the commands. `outputs` maps an -auto
        program to the exit status and output of its run, and `changes` edits its row."""
        commands = {}

        def run(cmd, timeout, *, cwd):
            self.assertEqual(timeout, 7)
            commands[cwd.name] = cmd
            return (*outputs[cwd.name], 1.5)

        def first_line(cmd):
            return "5.5.1" if cmd[0] == "ocamlopt" else "Z3 version 5.4.1 - 64 bit"

        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "source"
            (source / "examples").mkdir(parents=True)
            for name in outputs:
                (source / "examples" / f"{name}.gadt").write_bytes(SOURCE)
            table = io.StringIO()
            writer = csv.writer(table)
            writer.writerow(["program", "tier", "flags", "fixture_sha256"])
            writer.writerow(["plain", "gadt", "-full_annot", DIGEST])
            for name in outputs:
                writer.writerow([name, "gadt", "-auto -full_annot", changes.get(name, DIGEST)])
            results = Path(tmp) / "results.csv"
            results.write_text(HEADER + table.getvalue())
            with (mock.patch.object(default_search, "RESULTS", results),
                  mock.patch.object(default_search, "build", return_value=(source, "invargent")),
                  mock.patch.object(ev, "run", side_effect=run),
                  mock.patch.object(ev, "first_line", side_effect=first_line),
                  mock.patch.object(ev, "toolchain", side_effect=lambda **kw: [
                      "invargent: " + kw["revision"]]),
                  mock.patch("sys.argv", ["default_search.py", tmp]),
                  mock.patch("sys.stdout", new_callable=io.StringIO) as out,
                  mock.patch("sys.stderr", new_callable=io.StringIO) as err):
                status = 0
                try:
                    default_search.main()
                except SystemExit as stop:
                    status = stop.code
                return status, out.getvalue(), err.getvalue(), commands

    def test_table(self):
        status, out, err, commands = self.run_driver({
            "slow": (None, ""), "fails": (2, FAILED), "good": (0, ""),
            "refuted": (2, "Checker: [refuted] this does not follow\n")})
        self.assertEqual((status, err), (0, ""))
        lines = out.splitlines()
        self.assertEqual(lines[:3], [
            f"# invargent: {REVISION}", "# programs: 4",
            "# limits: InvarGenT 7 s per program, checker -check_timeout 60000 (60 s), 2 jobs"])
        rows = {row["program"]: row for row in csv.DictReader(lines[3:])}
        self.assertEqual({name: (row["outcome"], row["rejection_kind"])
                          for name, row in rows.items()},
                         {"slow": ("timeout", ""), "fails": ("rejects", "search_failure"),
                          "good": ("accepts", ""), "refuted": ("checker rejects", "")})
        for name, row in rows.items():
            self.assertEqual((row["flags"], row["fixture_sha256"]), ("-full_annot", DIGEST))
            self.assertNotIn("-auto", commands[name])
            self.assertIn("-full_annot", commands[name])

    def test_a_failure_refuses_the_table_but_not_the_other_programs(self):
        for output, changes, message in (
                ((-9, ""), {}, "bad: exit -9 without a verdict"),
                ((2, "Checker: the solver z3 -in stopped\n"), {}, "bad: exit 2 without a verdict"),
                ((2, "Internal error in type inference\n"), {},
                 "bad: exit 2 without an answer of the search"),
                ((2, FAILED), {"bad": "0"}, "fixture: recorded 0")):
            with self.subTest(message=message):
                status, out, err, commands = self.run_driver(
                    {"bad": output, "good": (2, FAILED)}, **changes)
                self.assertEqual((status, out), (1, ""))
                self.assertIn(message, err)
                self.assertTrue(err.endswith("No table: 1 of 2 programs failed\n"), err)
                self.assertIn("good", commands)


if __name__ == "__main__":
    unittest.main()

"""Run the driver on a small benchmark set with a stand-in for the two compilers."""

import csv
import hashlib
import io
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest import mock

import evaluate as ev
import witness_queries


SOURCE = b"let f = 1\n"
PLAIN = "(push 1)\n(assert (not (<= x 1.0)))\n(check-sat)\n(pop 1)\n"
# Two solver calls and two quantifiers still make one query.
QUANTIFIED = ("(push 1)\n(assert (not (exists ((y Real)) (forall ((z Real)) (<= y z)))))\n"
              "(check-sat)\n(check-sat)\n(pop 1)\n")
HEAD = "(set-logic ALL)\n"
REJECTION = 'File "{}.gadt", line 1, characters 0-3:\nNo answer in type\n'
SAME = {"before": (0, HEAD + PLAIN + QUANTIFIED, "val f : Int\n"),
        "after": (0, HEAD + PLAIN, "val f : Int\n")}


class WitnessQueries(unittest.TestCase):
    def run_driver(self, runs, *, change=None):
        """Return exit status, stdout, stderr and the commands. `runs` maps a program to
        the exit status, solver log and interface of its run by each compiler, and the
        output, by default a rejection. `change` edits the later revision's tree."""
        commands = []

        def build(scratch, revision):
            source = scratch / "source"
            (source / "examples").mkdir(parents=True)
            (source / "bench").mkdir()
            (source / "bench/programs.tsv").write_text("# name\ttier\tflags\tnote\n" + "".join(
                f"{name}\tsprint\t-prefer_guess\t\n" for name in runs))
            for name in runs:
                (source / f"examples/{name}.gadt").write_bytes(SOURCE)
            compiler = source / "compiler"
            compiler.write_text(revision)
            if change and revision == witness_queries.AFTER:
                change(source)
            return source, compiler

        def compile(cmd, *, cwd, **kwargs):
            side = {witness_queries.BEFORE: "before",
                    witness_queries.AFTER: "after"}[cmd[4].read_text()]
            commands.append(cmd)
            status, log, interface, *out = runs[cwd.name][side]
            (cwd / "log.smt2").write_text(log)
            (cwd / f"{cwd.name}.gadti").write_text(interface)
            out = "".join(out) or REJECTION.format(cwd.name)
            return subprocess.CompletedProcess(cmd, status, out.encode(), b"")

        def first_line(cmd):
            meta = ev.parse_header_meta(
                ev.read_csv_with_header(witness_queries.RESULTS, strict=True)[0])
            return meta["ocaml" if cmd[0] == "ocamlopt" else "z3"]

        with (tempfile.TemporaryDirectory() as tmp,
              mock.patch.object(witness_queries, "build", side_effect=build),
              mock.patch.object(witness_queries.subprocess, "run", side_effect=compile),
              mock.patch.object(ev, "first_line", side_effect=first_line),
              mock.patch.object(ev, "toolchain", side_effect=lambda **kw: [
                  "invargent: " + kw["revision"]]),
              mock.patch("sys.argv", ["witness_queries.py", tmp]),
              mock.patch("sys.stdout", new_callable=io.StringIO) as out,
              mock.patch("sys.stderr", new_callable=io.StringIO) as err):
            status = 0
            try:
                witness_queries.main()
            except SystemExit as stop:
                status = stop.code
            return status, out.getvalue(), err.getvalue(), commands

    def test_table(self):
        status, out, err, commands = self.run_driver({
            "p": SAME,
            "gained": dict(SAME, before=(2, HEAD + QUANTIFIED, "")),
            "slow": dict(SAME, before=(124, HEAD + "(push 1)\n", ""))})
        self.assertEqual((status, err), (0, ""))
        lines = out.splitlines()
        self.assertIn("# invargent: " + witness_queries.AFTER, lines)
        self.assertIn("# before: " + witness_queries.BEFORE, lines)
        self.assertIn("# programs: 3", lines)
        rows = list(csv.reader(line for line in lines if not line.startswith("#")))
        tail = ["-prefer_guess", hashlib.sha256(SOURCE).hexdigest()]
        self.assertEqual(rows[1:], [
            ["p", "accepts", "2", "1", "accepts", "1", "0", *tail],
            ["gained", "rejects", "", "", "accepts", "1", "0", *tail],
            ["slow", "timeout", "", "", "accepts", "1", "0", *tail]])
        self.assertTrue(all("-prefer_guess" in cmd for cmd in commands))

    def test_a_failure_refuses_the_table_but_not_the_other_programs(self):
        for after, message in (
                ((0, HEAD + PLAIN, "val f : Bool\n"), "the two compilers infer different types"),
                ((1, HEAD, ""), "exit 1 without a rejection"),
                ((2, HEAD, "", "Checker: the solver z3 -in stopped\n"),
                 "exit 2 without a rejection: Checker: the solver z3 -in stopped"),
                ((0, HEAD + PLAIN + "(push 1)\n", "val f : Int\n"), "an open query"),
                ((0, HEAD + "(push 1)\n" + PLAIN, "val f : Int\n"), "an open query"),
                ((0, HEAD + "(assert (forall ((x Real)) (<= x x)))\n" + PLAIN, "val f : Int\n"),
                 "a quantifier outside the queries")):
            with self.subTest(message=message):
                status, out, err, commands = self.run_driver(
                    {"bad": dict(SAME, after=after), "good": SAME})
                self.assertEqual((status, out), (1, ""))
                self.assertIn("bad: ", err)
                self.assertIn(message, err)
                self.assertTrue(err.endswith("No table: 1 of 2 programs failed\n"), err)
                self.assertEqual(len(commands), 4)

    def test_the_revisions_must_have_the_same_programs(self):
        for path, text in (("examples/p.gadt", "let f = 2\n"),
                           ("bench/programs.tsv", "p\tsprint\t\t\n")):
            with self.subTest(path=path):
                status, out, err, commands = self.run_driver(
                    {"p": SAME}, change=lambda source: (source / path).write_text(text))
                self.assertEqual((status, out, commands), (1, "", []))
                self.assertEqual(err, "No table: the two revisions have different programs\n")


if __name__ == "__main__":
    unittest.main()

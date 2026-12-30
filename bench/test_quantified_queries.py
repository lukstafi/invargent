"""Run the driver on a small results.csv with a stand-in for the compiler."""

import csv
import hashlib
import io
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest import mock

import evaluate as ev
import quantified_queries


REVISION = "a" * 40
HEADER = (f"# invargent: {REVISION}\n# ocaml: 5.5.1\n# z3: Z3 version 5.4.1 - 64 bit\n"
          "# limits: InvarGenT 180 s per program, checker -check_timeout 60000 (60 s)\n")
SOURCE = b"let f = 1\n"
SIGNATURE = "val f : Int\n"
CHECKED = "Checker: 7 obligations, 5 solver queries (2 quantified), 0.004s\n"
WINNER = "InvarGenT: Auto settings: -prefer_guess (attempt 5)\n"
SUMMARY = CHECKED + WINNER


def results_row(name, **changes):
    # queries and quantified count Horn clauses in results.csv.
    return {"program": name, "invargent": "accepts", "checker_verdict": "accepted",
            "obligations": "7", "queries": "90", "quantified": "80", "flags": "-auto",
            "auto_settings": "-prefer_guess", "auto_attempt": "5",
            "fixture_sha256": hashlib.sha256(SOURCE).hexdigest(),
            "signature_sha256": ev.signature_sha256(ev.normalize(SIGNATURE)), **changes}


class QuantifiedQueries(unittest.TestCase):
    def run_driver(self, rows, outputs=None, header=HEADER, manifest=None):
        """Return exit status, stdout, stderr and the commands. `outputs` maps a program
        to the exit status and output of its compiler run. `manifest` lists the names and
        flags of the benchmark set, by default those of `rows`."""
        commands = {}

        def compile(cmd, *, cwd, **kwargs):
            name = Path(cwd).name
            commands[name] = cmd
            status, out = (outputs or {}).get(name, (0, SUMMARY))
            (cwd / f"{name}.gadti").write_text(SIGNATURE)
            return subprocess.CompletedProcess(cmd, status, out.encode(), b"")

        def first_line(cmd):
            return ("5.5.1" if cmd[0] == "ocamlopt"
                    else "Z3 version 5.4.1 - 64 bit - build hashcode " + "0" * 40)

        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "source"
            (source / "examples").mkdir(parents=True)
            (source / "bench").mkdir()
            (source / "bench/programs.tsv").write_text("# name\ttier\tflags\ttags\tnote\n" + "".join(
                f"{name}\tsprint\t{flags}\t\t\n"
                for name, flags in manifest or [(r["program"], r["flags"]) for r in rows]))
            table = io.StringIO()
            writer = csv.DictWriter(table, list(rows[0]))
            writer.writeheader()
            writer.writerows(rows)
            results = Path(tmp) / "results.csv"
            results.write_text(header + table.getvalue())
            for row in rows:
                (source / "examples" / f"{row['program']}.gadt").write_bytes(SOURCE)
            with (mock.patch.object(quantified_queries, "RESULTS", results),
                  mock.patch.object(quantified_queries, "build",
                                    return_value=(source, "invargent")) as build,
                  mock.patch.object(quantified_queries.subprocess, "run", side_effect=compile),
                  mock.patch.object(ev, "first_line", side_effect=first_line),
                  mock.patch.object(ev, "toolchain", return_value=["invargent: " + REVISION]),
                  mock.patch("sys.argv", ["quantified_queries.py", tmp]),
                  mock.patch("sys.stdout", new_callable=io.StringIO) as out,
                  mock.patch("sys.stderr", new_callable=io.StringIO) as err):
                status = 0
                try:
                    quantified_queries.main()
                except SystemExit as stop:
                    status = stop.code
                if build.called:
                    self.assertEqual(build.call_args.args[1], REVISION)
            return status, out.getvalue(), err.getvalue(), commands

    def test_table(self):
        rows = [results_row("p"), results_row("no", invargent="rejects", checker_verdict=""),
                results_row("q", flags="", obligations="0", auto_settings="", auto_attempt="")]
        silent = "Checker: 0 obligations, 0 solver queries (0 quantified), 0.000s\n"
        status, out, err, commands = self.run_driver(rows, {"q": (0, silent)})
        self.assertEqual((status, err), (0, ""))
        header = [line for line in out.splitlines() if line.startswith("#")]
        self.assertEqual(header, [
            f"# invargent: {REVISION}", "# programs: 2",
            "# limits: 600 s per compiler run, checker -check_timeout 60000 (60 s)"])
        digest = rows[0]["fixture_sha256"]
        self.assertEqual(out.splitlines()[len(header):], [
            "program,obligations,queries,quantified,flags,fixture_sha256",
            f"p,7,5,2,-auto,{digest}", f"q,0,0,0,,{digest}"])
        self.assertEqual(sorted(commands), ["p", "q"])
        self.assertIn("-time", commands["p"])
        self.assertIn("-auto", commands["p"])

    def test_a_failure_refuses_the_table_but_not_the_other_programs(self):
        rejection = "Checker: [undecided] the solver could not decide this\n"
        for change, output, message in (
                ({}, (2, rejection), "bad: accepted in results.csv, but exit 2: " + rejection),
                ({}, (124, ""), "bad: accepted in results.csv, but exit 124"),
                ({}, (0, ""), "bad: expected one checker timing summary, found 0"),
                ({}, (0, SUMMARY * 2), "bad: expected one checker timing summary, found 2"),
                ({}, (0, SUMMARY.replace(" (2 quantified)", "")),
                 "bad: the compiler does not count quantified queries"),
                ({}, (0, CHECKED), "bad: expected one line of -auto settings, found 0"),
                ({}, (0, SUMMARY.replace("5)", "4)")), "winning settings: recorded"),
                ({"obligations": "8"}, (0, SUMMARY), "obligations: recorded 8, found 7"),
                ({"signature_sha256": "0"}, (0, SUMMARY), "signature: recorded 0"),
                ({"fixture_sha256": "0"}, (0, SUMMARY), "fixture: recorded 0"),
                ({"checker_verdict": ""}, (0, SUMMARY), "expected a checked program for 'bad'")):
            with self.subTest(message=message):
                status, out, err, commands = self.run_driver(
                    [results_row("bad", **change), results_row("good")], {"bad": output})
                self.assertEqual((status, out), (1, ""))
                self.assertIn(message, err)
                self.assertTrue(err.endswith("No table: 1 of 2 programs failed\n"), err)
                self.assertIn("good", commands)

    def test_results_of_a_selection(self):
        p = results_row("p")
        rejected = results_row("p", invargent="rejects", checker_verdict="")
        both = [("p", "-auto"), ("q", "")]
        for rows, manifest, differ in (([p], both, "q"), ([rejected], both, "q"),
                                       ([p, results_row("q")], both, "q"),
                                       ([p, results_row("r")], both[:1], "r"),
                                       ([p, p], both[:1], "")):
            with self.subTest(rows=len(rows), manifest=manifest):
                status, out, err, commands = self.run_driver(rows, manifest=manifest)
                self.assertEqual((status, out, commands), (1, "", {}))
                self.assertEqual(err, f"No table: results.csv has {len(rows)} rows for the "
                                      f"{len(manifest)} programs of the manifest. "
                                      f"Programs that differ: {differ}\n")

    def test_recorded_versions(self):
        for old, new, message in (("ocaml: 5.5.1", "ocaml: 5.4.0", "OCaml: recorded 5.4.0"),
                                  ("5.4.1", "5.4.0", "Z3: recorded"),
                                  ("60000 (60 s)", "1500 ms", "checker limit: recorded")):
            with self.subTest(message=message), self.assertRaisesRegex(ValueError, message):
                self.run_driver([results_row("p")], header=HEADER.replace(old, new))
        status, out, err, _ = self.run_driver(
            [results_row("p")], header=HEADER.replace(REVISION, REVISION + "-dirty"))
        self.assertEqual((status, out), (2, ""))
        self.assertIn("must name a clean compiler commit", err)


if __name__ == "__main__":
    unittest.main()

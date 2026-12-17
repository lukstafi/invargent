#!/usr/bin/env python3
"""Controls for single-source mutation, checking and execution."""

from pathlib import Path
import shutil
import sys
import unittest
from unittest.mock import patch

import mutation_study as study


class Sampling(unittest.TestCase):
    def test_sites(self):
        raw = """(* 333 ≤ 7 *)
datatype D : int
datacons A : ∀n, m, k[k=max(m,n) ∧ 0≤n]. Integer k ⟶ D (n+2)
type D += B : D 3
external let p : Integer 99 = "98"
let rec f : Integer 9 → Bool = fun n ->
  assert num 5 <= n;
  if (n) <= 4 && n ≤ 6 then True else
    match n with x when (-1)*x ≤ (x - 7) -> True | _ -> False
test (f 8)
""".encode()
        tests, sites = study.probe("control", raw, [])
        self.assertEqual(tests, 1)
        self.assertEqual([(kind, raw[a:b].decode()) for a, b, kind in sites], [
            ("premise", "k=max(m,n)"), ("premise", "0≤n"),
            ("index", "2"), ("index", "3"),
            ("guard", "<="), ("literal", "4"), ("guard", "≤"), ("literal", "6"),
            ("literal", "-1"), ("guard", "≤"), ("literal", "7")])
        counts, edits = study.sample("control", raw, sites)
        self.assertEqual(counts, [3, 4, 4])
        self.assertEqual(len(edits), 6)
        self.assertEqual(study.sample("control", raw, reversed(sites)), (counts, edits))

    def test_replacements(self):
        self.assertEqual(study.replacement("guard", "≤"), " + 1 ≤")
        self.assertEqual(study.replacement("premise", "n=max(m,k)"), "0 = 0")
        self.assertEqual(study.replacement("literal", "-1"), "0")
        self.assertEqual(study.replacement("index", str(2**62 - 1)), str(2**62 - 2))
        self.assertEqual(study.sample("empty", b"let x = True", []), ([0, 0, 0], []))

    def test_independent_edits(self):
        plan = ("program,edit,start,end,replacement,flags,fixture_sha256\n"
                "x,original,,,,,id\nx,literal,0,1,2,,\nx,literal,2,3,3,,\n")
        with patch.object(study.ev, "read_fixture", return_value=(b"1+2", "id")):
            self.assertEqual([src for _, src, _ in study.jobs(plan)],
                             [b"1+2", b"2+2", b"1+3"])

    def test_broken_edit_invalidates_plan(self):
        published = [{"program": "control", "invargent": "accepts"}]
        with (patch.object(study.ev, "read_csv_with_header", return_value=([], [], published)),
              patch.object(study.ev, "load_programs", return_value=[("control", "", "", "", "")]),
              patch.object(study.ev, "read_fixture", return_value=(b"let x = 1", "id")),
              patch.object(study, "replacement", return_value=")")):
            with self.assertRaisesRegex(ValueError, "probe failed"):
                study.make_plan()

    def test_retry_only_failed_compiles(self):
        cases = [dict(program="x", edit="literal", start=str(i), end=str(i+1), compile=c)
                 for i, c in enumerate(["failed", "ok", ""])]
        jobs = [(row, b"source", []) for row in cases]
        with patch.object(study.ev, "read_csv_with_header",
                          return_value=(["plan_sha256: abc"], [], cases)):
            self.assertEqual(study.retry_exports(jobs, "abc"),
                             [(cases[0], b"source", ["-full_annot"])])
            with self.assertRaisesRegex(ValueError, "different plan"):
                study.retry_exports(jobs, "def")
            with self.assertRaisesRegex(ValueError, "exactly once"):
                study.retry_exports(jobs[1:], "abc")

    def test_changed_plan(self):
        with self.assertRaisesRegex(ValueError, "differs"):
            study.run_study("")


@unittest.skipUnless(shutil.which("timeout"), "execution controls need GNU timeout")
class Execution(unittest.TestCase):
    def check(self, source, *flags, edit="original"):
        row = dict(program="control", edit=edit, start="", end="")
        return study.run_job((row, source.encode(), flags))[4:]

    def test_checker_on(self):
        self.assertEqual(self.check("let x = 1")[:4], ["accepted", "ok", "ok", "ok"])
        with self.assertRaisesRegex(ValueError, "no checker summary"):
            self.check("let x = 1", "-no_check")

    def test_export_error(self):
        out = "Checker: 1 obligations, 1 solver queries, 0.010s\nNo space left on device"
        with patch.object(study.ev, "run", return_value=(2, out, 0)):
            for edit in ("literal", "original"):
                with self.assertRaisesRegex(ValueError, "compiler error"):
                    self.check("let x = 1", edit=edit)

    def test_mutant_tool_error(self):
        for status, diagnostic in [(2, "Internal error while inferring x (unexpected Not_found)"),
                                   (2, "Checker: z3 stopped responding"),
                                   (2, "Fatal error: exception Stack_overflow"),
                                   (-9, "")]:
            with self.subTest(status=status, diagnostic=diagnostic), patch.object(
                    study.ev, "run", return_value=(status, diagnostic, 0)):
                result = self.check("let x = 1", edit="literal")
                self.assertEqual(result[:4], ["tool_error", "", "", ""])
                self.assertIn(f"({status}): {diagnostic}", result[4])
                for edit in ("original", "excluded"):
                    with self.assertRaisesRegex(ValueError, "compiler error"):
                        self.check("let x = 1", edit=edit)

    def test_checker_refusal(self):
        source = study.ev.read_fixture("liquid_bsearch2_harder4_exact")[0].decode()
        self.assertEqual(self.check(source)[:4], ["refuted", "", "", ""])

    def test_false_test(self):
        result = self.check("let rec f x = x\ntest (f False)")
        self.assertEqual(result[:4], ["accepted", "ok", "ok", "assertion"], result)

    def test_keep_false_arm(self):
        # The trusted primitive lies about its result so the clause is
        # reachable despite its index. Dropping it would return True.
        source = """datatype Tag : int
datacons A : Tag 0
datacons B : Tag 1
external let bad : Tag 1 = "A"
let rec f : Tag 1 → Bool = function A -> assert false | _ -> True
test (f bad)
"""
        result = self.check(source)
        self.assertEqual(result[:4], ["accepted", "ok", "ok", "assertion"], result)

    def test_primitive_assertion(self):
        result = self.check('external let x : Bool = "assert false"')
        self.assertEqual(result[:4], ["accepted", "ok", "ok", "assertion"], result)

    def test_other_exception(self):
        result = self.check('external let x : Integer 1 = "1 / 0"')
        self.assertEqual(result[:4], ["accepted", "ok", "ok", "other"], result)

    def test_compile_and_link_failures(self):
        self.assertEqual(self.check('external let x : Bool = "1"')[:4],
                         ["accepted", "failed", "", ""])
        self.assertEqual(self.check("external absent_prim : Bool → Bool\nlet x = absent_prim True")[:4],
                         ["accepted", "ok", "failed", ""])

    def test_timeout_is_not_success(self):
        with patch.object(study.ev, "run_split", side_effect=[
                (0, "", "", 0), (0, "", "", 0), (None, "", "", 30)]):
            self.assertEqual(study.run_export(".")[:3], ["ok", "ok", "timeout"])


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1].endswith(".exe"):
        study.PROBE = Path(sys.argv.pop(1)).resolve()
        study.ev.EXE = str(Path(sys.argv.pop(1)).resolve())
    unittest.main()

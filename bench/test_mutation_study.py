#!/usr/bin/env python3
"""Controls for single-source mutation, checking and execution.

Usage: python3 -B bench/test_mutation_study.py [--probe-bin PATH] [--main-bin PATH] [unittest
arguments...]. The options name GuardProbe.exe and Main.exe; without one the suite runs that binary
under _build.
"""

import csv
from hashlib import sha256
import io
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import mutation_study as study
from suite_options import take_binaries, write_wrapper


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

    def test_auto_row_is_planned_under_the_winning_settings(self):
        published = [{"program": "capped_pair", "invargent": "accepts"}]
        with (patch.object(study.ev, "read_csv_with_header", return_value=([], [], published)),
              patch.object(study.ev, "load_programs",
                           return_value=[["capped_pair", "sprint", "-auto", "", ""]]),
              patch.object(study, "probe", return_value=(0, [])) as probe):
            self.assertIn(",-iterations_timeout 24,", study.make_plan())
            self.assertEqual(probe.call_args.args[2], ["-iterations_timeout", "24"])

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
        # The legacy summary and the current one, which counts quantified queries.
        for summary in ("Checker: 1 obligations, 1 solver queries, 0.010s",
                        "Checker: 1 obligations, 1 solver queries (0 quantified), 0.010s"):
            out = summary + "\nNo space left on device"
            with patch.object(study.ev, "run", return_value=(2, out, 0)):
                for edit in ("literal", "original"):
                    with self.subTest(summary=summary, edit=edit), \
                            self.assertRaisesRegex(ValueError, "compiler error"):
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


class Reporting(unittest.TestCase):
    EVAL_REV = "1" * 40
    MUT_REV = "2" * 40
    RETRY_REV = "3" * 40
    EVAL_COMPILER = "a" * 64
    MUT_COMPILER = "b" * 64
    SHAS = {p: c * 64 for p, c in (("d1", "1"), ("g1", "2"), ("s1", "3"), ("s2", "4"))}

    @staticmethod
    def _write_csv(path, header, fields, rows):
        buf = io.StringIO()
        for line in header:
            buf.write("# " + line + "\n")
        writer = csv.writer(buf, lineterminator="\n")
        writer.writerow(fields)
        writer.writerows(rows)
        data = buf.getvalue().encode("utf-8")
        path.write_bytes(data)
        return data

    def _make_cohort(self, root):
        eval_path = root / "eval_results.csv"
        mut_dir = root / "mutation"
        mut_dir.mkdir()
        eval_header = [f"invargent: {self.EVAL_REV}", f"compiler_sha256: {self.EVAL_COMPILER}"]
        eval_fields = ["program", "tier", "invargent", "flags", "fixture_sha256"]
        eval_rows = [
            ["d1", "dsolve", "accepts", "-full_annot", self.SHAS["d1"]],
            ["g1", "gadt", "accepts", "", self.SHAS["g1"]],
            ["s1", "sprint", "accepts", "", self.SHAS["s1"]],
            ["s2", "sprint", "rejects", "-allow_dead_code", self.SHAS["s2"]],
        ]
        self._write_csv(eval_path, eval_header, eval_fields, eval_rows)

        plan_rows = [
            ["d1", "original", "", "", "", "0", "1", "1", "0", "-full_annot", self.SHAS["d1"]],
            ["d1", "guard", "10", "12", " + 1 <=", "", "", "", "", "", ""],
            ["d1", "literal", "20", "21", "2", "", "", "", "", "", ""],
            ["g1", "original", "", "", "", "0", "0", "0", "0", "", self.SHAS["g1"]],
            ["s1", "original", "", "", "", "1", "1", "0", "3", "", self.SHAS["s1"]],
            ["s1", "guard", "5", "7", " + 1 <=", "", "", "", "", "", ""],
            ["s1", "premise", "15", "20", "0 = 0", "", "", "", "", "", ""],
            ["s1", "index", "25", "26", "1", "", "", "", "", "", ""],
            ["s2", "excluded", "", "", "", "", "", "", "", "-allow_dead_code", self.SHAS["s2"]],
        ]
        plan_bytes = self._write_csv(mut_dir / "plan.csv", [], study.PLAN_FIELDS, plan_rows)
        plan_digest = sha256(plan_bytes).hexdigest()

        primary_header = [
            f"invargent: {self.MUT_REV}",
            f"compiler_sha256: {self.MUT_COMPILER}",
            f"plan_sha256: {plan_digest}",
        ]
        primary_rows = [
            ["d1", "original", "", "", "accepted", "ok", "failed", "", "link err"],
            ["g1", "original", "", "", "accepted", "ok", "ok", "ok", ""],
            ["s1", "original", "", "", "search_failure", "", "", "", "refused"],
            ["s2", "excluded", "", "", "search_failure", "", "", "", "refused"],
            ["d1", "guard", "10", "12", "accepted", "ok", "failed", "", "link err"],
            ["d1", "literal", "20", "21", "accepted", "failed", "", "", "compile err"],
            ["s1", "guard", "5", "7", "search_failure", "", "", "", "refused"],
            ["s1", "premise", "15", "20", "accepted", "failed", "", "", "compile err"],
            ["s1", "index", "25", "26", "refuted", "", "", "", "checker"],
        ]
        self._write_csv(mut_dir / "results.csv", primary_header, study.RESULT_FIELDS, primary_rows)

        retry_header = [
            f"retry: {study.RETRY_MARKER}",
            f"invargent: {self.RETRY_REV}",
            f"compiler_sha256: {self.MUT_COMPILER}",
            f"plan_sha256: {plan_digest}",
        ]
        retry_rows = [
            ["d1", "literal", "20", "21", "accepted", "ok", "failed", "", "link err"],
            ["s1", "premise", "15", "20", "accepted", "ok", "ok", "ok", ""],
        ]
        self._write_csv(mut_dir / "annotated.csv", retry_header, study.RESULT_FIELDS, retry_rows)
        return eval_path, mut_dir, eval_header, eval_fields, eval_rows, plan_rows, primary_header, primary_rows, retry_header, retry_rows

    def test_auto_row_agrees_through_its_winner(self):
        with tempfile.TemporaryDirectory() as directory:
            eval_path, mut_dir, header, fields, rows, *_ = self._make_cohort(Path(directory))
            fields = [*fields, "auto_settings"]
            for settings, error in (("-full_annot", None),
                                    ("-prefer_guess", "mismatch for d1: flags differ"),
                                    ("", "d1: -auto without recorded winning settings")):
                self._write_csv(eval_path, header, fields, [
                    [*row[:3], "-auto", row[4], settings] if row[0] == "d1" else [*row, ""]
                    for row in rows])
                with self.subTest(settings=settings):
                    if error is None:
                        study.report(eval_path, mut_dir)
                    else:
                        with self.assertRaisesRegex(ValueError, error):
                            study.report(eval_path, mut_dir)

    def test_coverage_tables_and_cli(self):
        expected = "\n".join([
            "| Tier | Originals | No eligible edit | Mutants | Accepted | Failed to link |",
            "|---|---:|---:|---:|---:|---:|",
            "| DSolve | 1 | 0 | 2 | 2 | 2 |",
            "| GADT | 1 | 1 | 0 | 0 | 0 |",
            "| Sprint | 1 | 0 | 3 | 1 | 0 |",
            "| Total | 3 | 1 | 5 | 3 | 2 |",
            "",
            "| Edit family | Eligible originals | Mutants | Accepted | Failed to link |",
            "|---|---:|---:|---:|---:|",
            "| Guard | 2 | 2 | 1 | 1 |",
            "| Literal | 1 | 1 | 1 | 1 |",
            "| Constructor | 1 | 2 | 1 | 0 |",
            "",
        ])
        with tempfile.TemporaryDirectory() as tmp:
            eval_path, mut_dir, *_ = self._make_cohort(Path(tmp))
            self.assertEqual(study.report(eval_path, mut_dir), expected)
            proc = subprocess.run(
                [sys.executable, "-B", str(Path(study.__file__).resolve()),
                 "--report", "--evaluation", str(eval_path), "--mutation-dir", str(mut_dir)],
                capture_output=True, text=True, check=False)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertEqual(proc.stdout, expected)

    def test_refuses_mismatched_evaluation_cohorts(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            eval_path, mut_dir, eval_header, eval_fields, eval_rows, *_ = self._make_cohort(root)
            cases = [
                ("extra program", eval_header, eval_fields,
                 eval_rows + [["extra", "sprint", "accepts", "", "5" * 64]], "only in evaluation"),
                ("missing program", eval_header, eval_fields, eval_rows[:-1], "only in plan"),
                ("original rejected in eval", eval_header, eval_fields,
                 [[r[0], r[1], "rejects" if r[0] == "d1" else r[2], r[3], r[4]] for r in eval_rows],
                 "cohort mismatch for d1"),
                ("excluded accepted in eval", eval_header, eval_fields,
                 [[r[0], r[1], "accepts" if r[0] == "s2" else r[2], r[3], r[4]] for r in eval_rows],
                 "cohort mismatch for s2"),
                ("original sha differs", eval_header, eval_fields,
                 [[r[0], r[1], r[2], r[3], "f" * 64 if r[0] == "g1" else r[4]] for r in eval_rows],
                 "fixture_sha256 differs"),
                ("excluded sha differs", eval_header, eval_fields,
                 [[r[0], r[1], r[2], r[3], "f" * 64 if r[0] == "s2" else r[4]] for r in eval_rows],
                 "fixture_sha256 differs"),
                ("original flags differ", eval_header, eval_fields,
                 [[r[0], r[1], r[2], "" if r[0] == "d1" else r[3], r[4]] for r in eval_rows],
                 "flags differ"),
                ("excluded flags differ", eval_header, eval_fields,
                 [[r[0], r[1], r[2], "" if r[0] == "s2" else r[3], r[4]] for r in eval_rows],
                 "flags differ"),
                ("unknown tier", eval_header, eval_fields,
                 [[r[0], "other" if r[0] == "d1" else r[1], r[2], r[3], r[4]] for r in eval_rows],
                 "unknown tier"),
                ("unknown outcome", eval_header, eval_fields,
                 [[r[0], r[1], "unknown" if r[0] == "s2" else r[2], r[3], r[4]] for r in eval_rows],
                 "unknown outcome"),
                ("dirty provenance",
                 [f"invargent: {self.EVAL_REV} (uncommitted changes)",
                  f"compiler_sha256: {self.EVAL_COMPILER}"],
                 eval_fields, eval_rows, "missing or non-clean provenance"),
                ("unknown revision",
                 ["invargent: unknown", f"compiler_sha256: {self.EVAL_COMPILER}"],
                 eval_fields, eval_rows, "provenance: invargent is 'unknown'"),
                ("bad compiler hash",
                 [f"invargent: {self.EVAL_REV}", "compiler_sha256: missing"],
                 eval_fields, eval_rows, "provenance: compiler_sha256 is 'missing'"),
                ("duplicate provenance", eval_header + [eval_header[0]],
                 eval_fields, eval_rows, "duplicate provenance"),
                ("missing column", eval_header, eval_fields[:-1],
                 [r[:-1] for r in eval_rows], "missing required columns"),
                ("duplicate column", eval_header, eval_fields + ["tier"],
                 [r + [r[1]] for r in eval_rows], "duplicate columns"),
            ]
            for name, hdr, flds, rows, pattern in cases:
                with self.subTest(name=name):
                    self._write_csv(eval_path, hdr, flds, rows)
                    with self.assertRaisesRegex(ValueError, pattern):
                        study.report(eval_path, mut_dir)

            # CLI emits nothing to stdout when refusing a mismatched cohort.
            self._write_csv(eval_path, eval_header, eval_fields, eval_rows[:-1])
            proc = subprocess.run(
                [sys.executable, "-B", str(Path(study.__file__).resolve()),
                 "--report", "--evaluation", str(eval_path), "--mutation-dir", str(mut_dir)],
                capture_output=True, text=True, check=False)
            self.assertEqual(proc.returncode, 1)
            self.assertEqual(proc.stdout, "")
            self.assertIn("only in plan", proc.stderr)

    def test_refuses_mismatched_mutation_tables(self):
        def run_bad(mutator, pattern):
            with tempfile.TemporaryDirectory() as tmp:
                cohort = self._make_cohort(Path(tmp))
                mutator(*cohort)
                with self.assertRaisesRegex(ValueError, pattern):
                    study.report(cohort[0], cohort[1])

        def bad_primary_digest(_ev, mut_dir, _eh, _ef, _er, _pr, ph, prows, _rh, _rrows):
            self._write_csv(mut_dir / "results.csv",
                            [ph[0], ph[1], "plan_sha256: " + "0" * 64],
                            study.RESULT_FIELDS, prows)

        def bad_retry_digest(_ev, mut_dir, _eh, _ef, _er, _pr, _ph, _prows, rh, rrows):
            self._write_csv(mut_dir / "annotated.csv",
                            [rh[0], rh[1], rh[2], "plan_sha256: " + "0" * 64],
                            study.RESULT_FIELDS, rrows)

        def bad_retry_compiler(_ev, mut_dir, _eh, _ef, _er, _pr, _ph, _prows, rh, rrows):
            self._write_csv(mut_dir / "annotated.csv",
                            [rh[0], rh[1], "compiler_sha256: " + "c" * 64, rh[3]],
                            study.RESULT_FIELDS, rrows)

        def missing_retry_marker(_ev, mut_dir, _eh, _ef, _er, _pr, _ph, _prows, rh, rrows):
            self._write_csv(mut_dir / "annotated.csv", rh[1:], study.RESULT_FIELDS, rrows)

        def unexpected_retry_marker(_ev, mut_dir, _eh, _ef, _er, _pr, ph, prows, _rh, _rrows):
            self._write_csv(mut_dir / "results.csv",
                            [f"retry: {study.RETRY_MARKER}", *ph], study.RESULT_FIELDS, prows)

        def missing_primary_row(_ev, mut_dir, _eh, _ef, _er, _pr, ph, prows, _rh, _rrows):
            self._write_csv(mut_dir / "results.csv", ph, study.RESULT_FIELDS, prows[:-1])

        def missing_retry_row(_ev, mut_dir, _eh, _ef, _er, _pr, _ph, _prows, rh, rrows):
            self._write_csv(mut_dir / "annotated.csv", rh, study.RESULT_FIELDS, rrows[:-1])

        def extra_retry_row(_ev, mut_dir, _eh, _ef, _er, _pr, _ph, _prows, rh, rrows):
            self._write_csv(mut_dir / "annotated.csv", rh, study.RESULT_FIELDS,
                            rrows + [["d1", "guard", "10", "12", "accepted", "ok", "ok", "ok", ""]])

        def accepted_excluded(_ev, mut_dir, _eh, _ef, _er, _pr, ph, prows, _rh, _rrows):
            bad = [r if r[1] != "excluded" else ["s2", "excluded", "", "", "accepted", "ok", "ok", "ok", ""]
                   for r in prows]
            self._write_csv(mut_dir / "results.csv", ph, study.RESULT_FIELDS, bad)

        def inconsistent_stage(_ev, mut_dir, _eh, _ef, _er, _pr, ph, prows, _rh, _rrows):
            bad = [r if r[:2] != ["s1", "guard"] else ["s1", "guard", "5", "7", "search_failure", "ok", "", "", ""]
                   for r in prows]
            self._write_csv(mut_dir / "results.csv", ph, study.RESULT_FIELDS, bad)

        def baseline_tool_error(_ev, mut_dir, _eh, _ef, _er, _pr, ph, prows, _rh, _rrows):
            bad = [r if r[:2] != ["s1", "original"] else ["s1", "original", "", "", "tool_error", "", "", "", "err"]
                   for r in prows]
            self._write_csv(mut_dir / "results.csv", ph, study.RESULT_FIELDS, bad)

        def excluded_tool_error(_ev, mut_dir, _eh, _ef, _er, _pr, ph, prows, _rh, _rrows):
            bad = [r if r[:2] != ["s2", "excluded"] else ["s2", "excluded", "", "", "tool_error", "", "", "", "err"]
                   for r in prows]
            self._write_csv(mut_dir / "results.csv", ph, study.RESULT_FIELDS, bad)

        def retry_ends(verdict, *stages):
            def mutate(_ev, mut_dir, _eh, _ef, _er, _pr, _ph, _prows, rh, rrows):
                self._write_csv(mut_dir / "annotated.csv", rh, study.RESULT_FIELDS,
                                [*rrows[:-1], [*rrows[-1][:4], verdict, *stages, ""]])
            return mutate

        def primary_compile_timeout(_ev, mut_dir, _eh, _ef, _er, _pr, ph, prows, _rh, _rrows):
            # Only a failed compile is retried, so this row has no second chance.
            bad = [r if r[:2] != ["d1", "guard"] else [*r[:5], "timeout", "", "", ""]
                   for r in prows]
            self._write_csv(mut_dir / "results.csv", ph, study.RESULT_FIELDS, bad)

        def bad_plan_counts(_ev, mut_dir, _eh, _ef, _er, plan_rows, _ph, _prows, _rh, _rrows):
            bad = [r if r[:2] != ["d1", "original"] else [*r[:6], "2", *r[7:]] for r in plan_rows]
            self._write_csv(mut_dir / "plan.csv", [], study.PLAN_FIELDS, bad)

        for label, fn, pattern in [
            ("primary plan digest", bad_primary_digest, "plan_sha256 does not match"),
            ("retry plan digest", bad_retry_digest, "plan_sha256 does not match"),
            ("retry compiler", bad_retry_compiler, "compiler_sha256 changed"),
            ("missing retry marker", missing_retry_marker, "retry marker"),
            ("unexpected retry marker", unexpected_retry_marker, "unexpected retry marker"),
            ("missing primary row", missing_primary_row, "row keys do not match"),
            ("missing retry row", missing_retry_row, "row keys do not match"),
            ("extra retry row", extra_retry_row, "row keys do not match"),
            ("accepted excluded", accepted_excluded, "excluded program accepted"),
            ("inconsistent stage", inconsistent_stage, "inconsistent stages"),
            ("original tool_error", baseline_tool_error, "inconsistent stages"),
            ("excluded tool_error", excluded_tool_error, "inconsistent stages"),
            ("plan counts mismatch", bad_plan_counts, "sample count"),
            *((f"retry {verdict} {compiled}", retry_ends(verdict, compiled, "", ""),
               r"unaccounted accepted mutant \('s1', 'premise'")
              for verdict, compiled in (("timeout", ""), ("tool_error", ""),
                                        ("search_failure", ""), ("accepted", "failed"),
                                        ("accepted", "timeout"))),
            ("primary compile timeout", primary_compile_timeout,
             r"unaccounted accepted mutant \('d1', 'guard'"),
        ]:
            with self.subTest(case=label):
                run_bad(fn, pattern)

        # A tool_error on a mutant edit stays valid and counts as non-accepted.
        with tempfile.TemporaryDirectory() as tmp:
            eval_path, mut_dir, _eh, _ef, _er, _pr, ph, prows, _rh, _rrows = self._make_cohort(Path(tmp))
            with_err = [r if r[:2] != ["s1", "guard"] else ["s1", "guard", "5", "7", "tool_error", "", "", "", "err"]
                        for r in prows]
            self._write_csv(mut_dir / "results.csv", ph, study.RESULT_FIELDS, with_err)
            self.assertIn("| Guard | 2 | 2 | 1 | 1 |", study.report(eval_path, mut_dir))

    def test_cli_rejects_report_flags_in_other_modes(self):
        script = str(Path(study.__file__).resolve())
        for flag in ("--evaluation", "--mutation-dir"):
            with self.subTest(flag=flag):
                proc = subprocess.run(
                    [sys.executable, "-B", script, "--plan", flag, "unused"],
                    capture_output=True, text=True, check=False)
                self.assertEqual(proc.returncode, 2)
                self.assertEqual(proc.stdout, "")
                self.assertIn("require --report", proc.stderr)

    def test_committed_mutation_archive_is_consistent(self):
        mut_dir = study.PLAN.parent
        _, _, plan_rows = study.ev.read_csv_with_header(mut_dir / "plan.csv", strict=True)
        baselines = [r for r in plan_rows if r["edit"] in ("original", "excluded")]
        originals = sum(r["edit"] == "original" for r in baselines)
        mutants = len(plan_rows) - len(baselines)
        eval_rows = [
            [r["program"], "sprint", "accepts" if r["edit"] == "original" else "rejects",
             r["flags"], r["fixture_sha256"]]
            for r in baselines
        ]
        with tempfile.TemporaryDirectory() as tmp:
            eval_path = Path(tmp) / "eval.csv"
            hdr = [f"invargent: {self.EVAL_REV}", f"compiler_sha256: {self.EVAL_COMPILER}"]
            flds = ["program", "tier", "invargent", "flags", "fixture_sha256"]
            self._write_csv(eval_path, hdr, flds, eval_rows)
            text = study.report(eval_path, mut_dir)
            total_line = next(l for l in text.splitlines() if l.startswith("| Total |"))
            cells = [c.strip() for c in total_line.strip("|").split("|")]
            self.assertEqual(int(cells[1]), originals)
            self.assertEqual(int(cells[3]), mutants)
            # Corrupting one fixture hash breaks cohort agreement.
            eval_rows[0][4] = "0" * 64 if eval_rows[0][4] != "0" * 64 else "1" * 64
            self._write_csv(eval_path, hdr, flds, eval_rows)
            with self.assertRaisesRegex(ValueError, "fixture_sha256 differs"):
                study.report(eval_path, mut_dir)


class CommandLine(unittest.TestCase):
    PROBE_TEST = "Sampling.test_sites"
    MAIN_TEST = "Execution.test_checker_refusal"

    def run_suite(self, *arguments):
        return subprocess.run([sys.executable, "-B", __file__, *arguments],
                              capture_output=True, text=True, timeout=600)

    @unittest.skipUnless(shutil.which("timeout"), "execution controls need GNU timeout")
    def test_named_tests_run_binaries_without_an_exe_suffix(self):
        with tempfile.TemporaryDirectory(prefix="it's ") as directory:
            probe, main = Path(directory, "probe"), Path(directory, "main")
            markers = write_wrapper(probe, study.PROBE), write_wrapper(main, study.ev.EXE)
            proc = self.run_suite("--probe-bin", str(probe), "--main-bin", str(main),
                                  self.PROBE_TEST, self.MAIN_TEST)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertIn("Ran 2 tests ", proc.stderr)
            for ran in markers:
                self.assertTrue(ran.exists(), f"the suite ran another binary: no {ran.name}")

    def test_missing_binary_is_refused_before_any_test(self):
        with tempfile.TemporaryDirectory() as directory:
            missing = Path(directory, "binary")
            for option in "--probe-bin", "--main-bin":
                with self.subTest(option=option):
                    proc = self.run_suite(option, str(missing), self.PROBE_TEST)
                    self.assertEqual(proc.returncode, 2, proc.stderr)
                    self.assertIn(f"{option}: not an executable file: {missing}", proc.stderr)
                    self.assertNotIn("Ran ", proc.stderr)


if __name__ == "__main__":
    (probe_bin, main_bin), unittest_argv = take_binaries(
        sys.argv, "--probe-bin", "--main-bin")
    study.PROBE = probe_bin or study.PROBE
    study.ev.EXE = str(main_bin or study.ev.EXE)
    unittest.main(argv=unittest_argv)

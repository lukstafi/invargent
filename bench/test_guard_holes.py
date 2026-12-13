"""End-to-end guard probes and controls for the corpus tally."""

import contextlib
import io
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

import guard_holes as gh


ROW = ["example", "sprint", "", "", ""]
MAXIMUM = """let maximum : ∀m, n, k [k=max (m, n)]. Integer m → Integer n → Integer k =
  fun a b -> if(b) ≤ (a)then a else b
""".encode()


class GuardHoles(unittest.TestCase):
    def test_source_ranges(self):
        source = """(* if x <= y then ... *)
external let id : ∀n. Integer n → Integer n = "fun x -> if x <= 0 then x else x"
let f a b = if True then
  if (if a <= b then a else a) <= b then a else a
  else a
let g a b = eif a <= b then a else b
let h = function
  | x when (* -> *) (0) <= x && x <= (5) -> 0
  | _ -> 0
let rec k x = x
test (match 0 with _ when 0 <= 1 -> True | _ -> True)
""".encode()
        sites = gh.probe("baseline", ROW, source)
        self.assertEqual([(kind, source[a:b]) for a, b, kind in sites], [
            ("if", b"(if a <= b then a else a) <= b"),
            ("if", b"a <= b"),
            ("eif", b"a <= b"),
            ("when", b"(0) <= x && x <= (5)"),
            ("when", b"0 <= 1")])

    def test_written_maximum(self):
        site, = gh.probe("baseline", ROW, MAXIMUM)
        self.assertEqual(gh.evaluate_site(ROW, MAXIMUM, site), ("accepted", "b <= a", None))

    def test_only_complete_programs_need_the_solver(self):
        row = ["example", "sprint", "-check_solver missing-guard-solver", "", ""]
        for mode in ("baseline", "check"):
            with self.assertRaisesRegex(RuntimeError, "Checker: .*missing-guard-solver"):
                gh.probe(mode, row, MAXIMUM)
        masked = MAXIMUM.replace("(b) ≤ (a)".encode(), b" ? ")
        hole, = gh.probe("report", row, masked)["holes"]
        self.assertEqual(hole["guard"]["replacement"]["text"], "b <= a")

    def test_bad_mask_aborts_the_run(self):
        with self.assertRaisesRegex(RuntimeError, "Named holes"):
            gh.probe("report", ROW, b"let f x = if ?x then x else x")
        with patch.object(gh, "probe", return_value="inference_failed"):
            with self.assertRaisesRegex(ValueError, "expected a hole report"):
                gh.evaluate_site(ROW, MAXIMUM, [0, 1, "if"])

    def test_clause_conjunction(self):
        source = """external let need_band : ∀k[0 ≤ k ∧ k ≤ 5]. Integer k → Integer 0 = "fun _ -> 0"
let f : ∀n. Integer n → Integer 0 = function
  | x when 0 <= x && x <= 5 -> need_band x
  | _ -> 0
""".encode()
        site, = gh.probe("baseline", ROW, source)
        self.assertEqual(gh.evaluate_site(ROW, source, site), ("index_only", None, None))

    def test_unavailable_explanations(self):
        reasons = ['one\tline\n"with quotes"', "another reason", 'one\tline\n"with quotes"']
        steps = [[0, 1, "if"], [1, 2, "when"], [2, 3, "eif"]]
        reports = [
            {"holes": [{"status": "unavailable", "goal": reason,
                        "start": {"offset": a + 1}, "end": {"offset": a + 2}}]}
            for (a, _, _), reason in zip(steps, reasons)
        ]
        output = io.StringIO()
        with patch.object(gh, "probe", side_effect=[steps, *reports]), contextlib.redirect_stdout(output):
            with patch.object(Path, "read_bytes", return_value=b"abc"):
                gh.run([ROW], jobs=1)
        header, baseline, *sites, _, _, tally, _ = output.getvalue().splitlines()
        self.assertEqual(header.split("\t")[-1], "unavailable_reason")
        self.assertEqual(baseline.split("\t")[-1], "")
        self.assertEqual(
            [json.loads(site.split("\t")[-1]) for site in sites], reasons)
        prefix = "# unavailable reasons "
        self.assertTrue(tally.startswith(prefix))
        self.assertEqual(json.loads(tally[len(prefix):]),
                         {reasons[0]: 2, reasons[1]: 1})

    def test_flags_and_baseline(self):
        source = """datatype Seed
datacons Pick : ∀i[i<=0]. Integer i ⟶ Seed
let only = function Pick n when 1 <= n -> True
let at_zero = only (Pick 0)
""".encode()
        self.assertEqual(gh.probe("baseline", ROW, source), "inference_failed")
        row = ["example", "sprint", "-allow_dead_code -full_annot", "", ""]
        self.assertEqual(len(gh.probe("baseline", row, source)), 1)

    def test_offers_are_checked(self):
        original = gh.probe
        checks = []

        def refute(mode, row, source):
            if mode == "check":
                checks.append(source)
                return "refuted"
            return original(mode, row, source)

        output = io.StringIO()
        with patch.object(gh, "probe", refute), contextlib.redirect_stdout(output):
            with patch.object(Path, "read_bytes", return_value=MAXIMUM):
                gh.run([ROW], jobs=1)
        self.assertEqual(checks, [MAXIMUM.replace("(b) ≤ (a)".encode(), b" b <= a ")])
        self.assertIn("eligible=1 offered=1 accepted=0", output.getvalue())

    def test_malformed_edits_fail_closed(self):
        site, = gh.probe("baseline", ROW, MAXIMUM)
        a, b, _ = site
        report = gh.probe("report", ROW, MAXIMUM[:a] + b" ? " + MAXIMUM[b:])
        guard = report["holes"][0]["guard"]
        with patch.object(gh, "probe", return_value=report):
            guard["condition"].append("n ≤ k")
            with self.assertRaisesRegex(ValueError, "unexpected replacement"):
                gh.evaluate_site(ROW, MAXIMUM, site)
            guard["condition"].pop()
            guard["replacement"]["start"]["offset"] -= 1
            with self.assertRaisesRegex(ValueError, "unexpected replacement"):
                gh.evaluate_site(ROW, MAXIMUM, site)
            guard.update(replacement=None, else_status="undecided")
            self.assertEqual(gh.evaluate_site(ROW, MAXIMUM, site), ("undecided", None, None))


if __name__ == "__main__":
    if len(sys.argv) == 2 and sys.argv[1].endswith(".exe"):
        gh.PROBE = Path(sys.argv.pop()).resolve()
    unittest.main()

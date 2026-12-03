#!/usr/bin/env python3
"""Smoke and regression tests for bench/evaluate.py.

Covers two fast benchmark programs (broader_guard and liquid_bsearch) in
default, --ablation, and --entry any modes using z3 (spacer and spacer_int),
plus unit controls for --entry any edge cases from #72: a missing solver, an
unsat verdict without a prediction, and a checker diagnostic containing a
semicolon. Temporary outputs go to $RUNNER_TEMP when set.

Outside scope: the full benchmark manifest, Eldarica, Golem, and --recheck.
"""
import csv
import os
import subprocess
import sys
import tempfile
import types
import unittest
from unittest import mock

sys.dont_write_bytecode = True

BENCH_DIR = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(BENCH_DIR)
EVALUATE_PY = os.path.join(BENCH_DIR, "evaluate.py")
sys.path.insert(0, BENCH_DIR)

import evaluate  # noqa: E402

SMOKE_PROGRAMS = ["broader_guard", "liquid_bsearch"]


def temp_parent():
    parent = os.environ.get("RUNNER_TEMP")
    return parent if parent and os.path.isdir(parent) else None


def read_text(path):
    with open(path) as f:
        return f.read()


def read_csv_rows(path):
    with open(path, newline="") as f:
        lines = [line for line in f if not line.startswith("#")]
    return list(csv.DictReader(lines))


def run_evaluate(cli_args, env=None):
    return subprocess.run(
        [sys.executable, "-B", EVALUATE_PY] + cli_args,
        cwd=ROOT,
        env=env,
        capture_output=True,
        text=True,
        timeout=180,
    )


class EvaluateSmokeTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not os.path.exists(evaluate.EXE):
            raise AssertionError(
                f"{evaluate.EXE} is missing; run `dune build` first"
            )

    def test_default_mode_smoke(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-smoke-default-", dir=temp_parent()
        ) as out:
            proc = run_evaluate([
                "--no-build", "--jobs", "2",
                "--solvers", "spacer,spacer_int",
                "--out", out,
            ] + SMOKE_PROGRAMS)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            for name in ("results.csv", "results.md", "toolchain.txt"):
                self.assertTrue(os.path.exists(os.path.join(out, name)), name)
            rows = {r["program"]: r for r in read_csv_rows(os.path.join(out, "results.csv"))}
            self.assertEqual(set(rows), set(SMOKE_PROGRAMS))
            for prog in SMOKE_PROGRAMS:
                self.assertEqual(rows[prog]["invargent"], "accepts", prog)
                self.assertEqual(rows[prog]["spacer"], "sat", prog)
                self.assertEqual(rows[prog]["spacer_model"], "passes", prog)
            md = read_text(os.path.join(out, "results.md"))
            for prog in SMOKE_PROGRAMS:
                self.assertIn(prog, md)

    def test_ablation_smoke_and_render(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-smoke-ablation-", dir=temp_parent()
        ) as out:
            proc = run_evaluate([
                "--no-build", "--ablation", "--jobs", "2",
                "--out", out,
            ] + SMOKE_PROGRAMS)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            csv_path = os.path.join(out, "ablation.csv")
            md_path = os.path.join(out, "ablation.md")
            self.assertTrue(os.path.exists(csv_path))
            self.assertTrue(os.path.exists(md_path))
            rows = read_csv_rows(csv_path)
            by_key = {(r["program"], r["strategy"]): r for r in rows}
            self.assertEqual(by_key[("broader_guard", "none")]["outcome"], "accepts")
            self.assertEqual(by_key[("broader_guard", "combined_guards")]["outcome"], "rejects")
            self.assertEqual(by_key[("liquid_bsearch", "none")]["outcome"], "accepts")
            self.assertEqual(by_key[("liquid_bsearch", "all")]["outcome"], "same")
            first_md = read_text(md_path)
            self.assertIn("broader_guard", first_md)
            render = run_evaluate(["--no-build", "--ablation-render", "--out", out])
            self.assertEqual(render.returncode, 0, render.stderr)
            self.assertEqual(read_text(md_path), first_md)

    def test_entry_any_smoke(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-smoke-entry-any-", dir=temp_parent()
        ) as out:
            proc = run_evaluate([
                "--no-build", "--entry", "any", "--jobs", "2",
                "--solvers", "spacer,spacer_int",
                "--out", out,
            ] + SMOKE_PROGRAMS)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            csv_path = os.path.join(out, "entry_any.csv")
            md_path = os.path.join(out, "entry_any.md")
            self.assertTrue(os.path.exists(csv_path))
            self.assertTrue(os.path.exists(md_path))
            rows = {r["program"]: r for r in read_csv_rows(csv_path)}
            self.assertEqual(set(rows), set(SMOKE_PROGRAMS))
            self.assertEqual(rows["broader_guard"]["any_expected"], "sat")
            self.assertEqual(rows["broader_guard"]["any_spacer"], "sat")
            self.assertEqual(rows["broader_guard"]["any_spacer_model"], "passes")
            self.assertEqual(rows["liquid_bsearch"]["entries_differ"], "yes")
            self.assertEqual(rows["liquid_bsearch"]["any_expected"], "unsat")
            self.assertEqual(rows["liquid_bsearch"]["any_spacer"], "unsat")
            self.assertEqual(rows["liquid_bsearch"]["any_spacer_int"], "unsat")
            md = read_text(md_path)
            self.assertIn("Every definite verdict agrees with the prediction for its reading.", md)


class EntryAnyControlsTest(unittest.TestCase):
    def test_entry_any_rejects_missing_solver(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-smoke-nosolver-", dir=temp_parent()
        ) as out:
            # Strip PATH so eldarica's `eld` binary cannot be found even on
            # machines where it is installed.
            env = dict(os.environ, PATH=out)
            proc = run_evaluate([
                "--no-build", "--entry", "any",
                "--solvers", "eldarica",
                "--out", out,
                "liquid_bsearch",
            ], env=env)
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn(
                "--entry any requires at least one installed requested CHC solver",
                proc.stderr,
            )

            unknown = run_evaluate([
                "--no-build", "--entry", "any",
                "--solvers", "no_such_solver",
                "--out", out,
                "liquid_bsearch",
            ])
            self.assertNotEqual(unknown.returncode, 0)
            self.assertIn(
                "--entry any requires at least one installed requested CHC solver",
                unknown.stderr,
            )

    def test_entry_any_rejects_ablation_combination(self):
        proc = run_evaluate(["--no-build", "--entry", "any", "--ablation"])
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn("--entry any cannot be combined with an ablation mode", proc.stderr)

    def test_unsat_verdict_without_prediction_is_reported(self):
        # Neither reading supplies a prediction because the default answer check
        # failed on reals and the integer answer check was undecided.
        row = {
            "program": "unpredicted_prog",
            "tier": "sprint",
            "entries_differ": "yes",
            "answer_solves": "fails",
            "answer_solves_int": "passes",
            "any_answer_solves": "fails",
            "any_answer_stops_at": ["the entry of main"],
            "any_answer_solves_int": "undecided",
            "any_answer_stops_at_int": [],
            "spacer": "sat",
            "spacer_model": "passes",
            "any_spacer": "unsat",
            "spacer_int": "sat",
            "spacer_int_model": "passes",
            "any_spacer_int": "unsat",
        }
        row["any_expected"] = evaluate.expected(row, "")
        row["any_expected_int"] = evaluate.expected(row, "_int")
        self.assertEqual(row["any_expected"], "")
        self.assertEqual(row["any_expected_int"], "")

        found = evaluate.disagreements([row], ["spacer", "spacer_int"])
        self.assertEqual(len(found), 2)
        for prog, solver, exp, verdict, detail in found:
            self.assertEqual(prog, "unpredicted_prog")
            self.assertEqual(exp, "no prediction")
            self.assertEqual(verdict, "unsat")
            self.assertIn("no prediction", detail)

        args = types.SimpleNamespace(infer_timeout=180, chc_timeout=60)
        md = evaluate.entry_any_markdown([row], ["spacer", "spacer_int"], ["test: 1"], args)
        self.assertIn("| unpredicted_prog | spacer | no prediction | unsat |", md)
        self.assertIn("| unpredicted_prog | spacer_int | no prediction | unsat |", md)
        self.assertNotIn("Every definite verdict agrees", md)

    def test_per_reading_unsat_without_prediction(self):
        # Reals predict unsat, but the integer reading supplies no prediction.
        row = {
            "program": "mixed_reading",
            "tier": "sprint",
            "entries_differ": "yes",
            "answer_solves": "passes",
            "answer_solves_int": "undecided",
            "any_answer_solves": "fails",
            "any_answer_stops_at": ["the entry of f"],
            "any_answer_solves_int": "fails",
            "any_answer_stops_at_int": ["the entry of f"],
            "any_spacer": "unsat",
            "any_spacer_int": "unsat",
        }
        row["any_expected"] = evaluate.expected(row, "")
        row["any_expected_int"] = evaluate.expected(row, "_int")
        self.assertEqual(row["any_expected"], "unsat")
        self.assertEqual(row["any_expected_int"], "")

        found = evaluate.disagreements([row], ["spacer", "spacer_int"])
        self.assertEqual(len(found), 1)
        self.assertEqual(found[0][:4], ("mixed_reading", "spacer_int", "no prediction", "unsat"))

    def test_diagnostic_with_semicolon_stays_one_item(self):
        # A single entry-obligation diagnostic with an internal "; " must stay
        # one item rather than splitting into a spurious non-entry fragment.
        multi = (
            "Checker: 1 obligations fail:\n"
            "  line 3, column 4, in the entry of f; solver detail\n"
        )
        items = evaluate.checker_items(multi)
        self.assertEqual(items, ["the entry of f; solver detail"])
        self.assertTrue(evaluate.only_entry_failures(items))

        single = "Checker: line 3, column 4, in the entry of f; solver detail\n"
        self.assertEqual(evaluate.checker_items(single), ["the entry of f; solver detail"])

        row = {
            "program": "semicolon_prog",
            "tier": "sprint",
            "predicates": 1,
            "rules": 2,
            "queries": 1,
            "roots": "f",
            "root_preconditions": "f: 0 <= n",
            "entries_differ": "yes",
            "any_export": "ok",
            "answer_solves": "passes",
            "any_answer_solves": "fails",
            "any_answer_stops_at": items,
            "spacer": "sat",
            "spacer_model": "passes",
            "any_spacer": "unsat",
        }
        row["any_expected"] = evaluate.expected(row, "")
        self.assertEqual(row["any_expected"], "unsat")
        self.assertEqual(evaluate.disagreements([row], ["spacer"]), [])

        with tempfile.TemporaryDirectory(
            prefix="invargent-smoke-semi-", dir=temp_parent()
        ) as out:
            args = types.SimpleNamespace(out=out, infer_timeout=180, chc_timeout=60)
            evaluate.write_entry_any([row], ["spacer"], ["test: 1"], args)
            written = read_csv_rows(os.path.join(out, "entry_any.csv"))
            self.assertEqual(len(written), 1)
            self.assertEqual(written[0]["any_answer_stops_at"], "the entry of f; solver detail")
            self.assertEqual(written[0]["any_expected"], "unsat")

        # Contrast: adding a non-entry obligation still classifies as non-entry.
        mixed = ["the entry of f; solver detail", "the definition of g"]
        self.assertFalse(evaluate.only_entry_failures(mixed))
        row_mixed = dict(row, any_answer_stops_at=mixed)
        self.assertEqual(evaluate.expected(row_mixed, ""), "")
        dis = evaluate.disagreements([row_mixed], ["spacer"])
        self.assertEqual(len(dis), 1)
        self.assertEqual(dis[0][2], "no prediction")

        # Exercise entry_any itself so the real export -> expected pipeline is
        # tested end-to-end with a semicolon inside an entry diagnostic.
        with tempfile.TemporaryDirectory(
            prefix="invargent-smoke-entry-semi-", dir=temp_parent()
        ) as work:
            horn_default = os.path.join(work, "semi.smt2")
            horn_body = (
                "; Clauses: 1 rules, 1 queries\n"
                "; Existential heads: 0\n"
                "; Quantified bodies: 0\n"
                "; pre_f\n"
                "; Entries (-horn_entry inferred): f\n"
                "(assert (forall ((n Real)) (=> (>= n 0) (pre_f n))))\n"
                "(check-sat)\n"
            )
            horn_any_body = (
                "; Clauses: 1 rules, 1 queries\n"
                "; Existential heads: 0\n"
                "; Quantified bodies: 0\n"
                "; pre_f\n"
                "; Entries (-horn_entry any): f\n"
                "(assert (forall ((n Real)) (pre_f n)))\n"
                "(check-sat)\n"
            )
            with open(horn_default, "w") as f:
                f.write(horn_body)
            with open(os.path.join(work, "semi.gadti"), "w") as f:
                f.write("val f : ∀n[0 ≤ n]. num(n) -> num(n)\n")

            def fake_export(cmd, path, res_arg, args_arg, work_arg):
                with open(path, "w") as f:
                    f.write(horn_any_body)
                return 1, multi, True

            def fake_solve(res_arg, prefix, *rest):
                res_arg[prefix + "spacer"] = "unsat"

            res = {"program": "semi", "tier": "sprint", "answer_solves": "passes"}
            st = evaluate.horn_stats(horn_default)
            args = types.SimpleNamespace(infer_timeout=180, chc_timeout=60)
            with mock.patch.object(evaluate, "export", side_effect=fake_export), \
                 mock.patch.object(evaluate, "solve", side_effect=fake_solve):
                evaluate.entry_any(res, "semi", st, horn_default, ["spacer"], [], work, args)
            self.assertEqual(res["any_expected"], "unsat")
            self.assertEqual(evaluate.disagreements([res], ["spacer"]), [])


if __name__ == "__main__":
    unittest.main(verbosity=2)

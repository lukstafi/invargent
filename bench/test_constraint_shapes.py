#!/usr/bin/env python3
"""Unit, hand-calculation, parity, and negative-control tests for FSCD E1 (#688).

Usage: python3 -B bench/test_constraint_shapes.py [--probe-bin PATH] [--main-bin PATH] [unittest
arguments...]. The two options name ShapeProbe.exe and Main.exe. An absent option falls back to
SHAPE_PROBE_BIN or INVARGENT_MAIN_BIN, then to the binary under _build. Every other word, test names
included, goes to unittest unchanged and in order (#958).
"""

from __future__ import annotations

import argparse
from contextlib import redirect_stderr
import copy
import csv
import io
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

BENCH_DIR = Path(__file__).resolve().parent
ROOT = BENCH_DIR.parent
if str(BENCH_DIR) not in sys.path:
    sys.path.insert(0, str(BENCH_DIR))

import constraint_shapes as cs  # noqa: E402
import evaluate  # noqa: E402
import recorded_flags  # noqa: E402
from suite_options import run_suite, write_wrapper  # noqa: E402


PROBE_BIN = Path(os.environ.get("SHAPE_PROBE_BIN", str(cs.DEFAULT_PROBE_BIN)))
MAIN_BIN = Path(os.environ.get("INVARGENT_MAIN_BIN", str(cs.DEFAULT_MAIN_BIN)))


def parse_cli(argv: list[str]) -> tuple[Path, Path, list[str]]:
    """Split this script's command line into the two binaries and unittest's own argv.

    Only `--probe-bin PATH` and `--main-bin PATH` (or `--probe-bin=PATH`) are read here, spelled in
    full: an abbreviation such as `--probe` goes to unittest, which refuses it. Every other word keeps
    its place in the list handed to unittest, so positional test names are never taken for binaries.
    """
    parser = argparse.ArgumentParser(add_help=False, allow_abbrev=False)
    parser.add_argument("--probe-bin", type=Path, default=PROBE_BIN)
    parser.add_argument("--main-bin", type=Path, default=MAIN_BIN)
    known, rest = parser.parse_known_args(argv[1:])
    return known.probe_bin.resolve(), known.main_bin.resolve(), [argv[0], *rest]


def run_probe_on_source(name: str, source: str, flags: list[str] | None = None) -> dict:
    with tempfile.TemporaryDirectory(prefix=f"test_e1_{name}_") as td:
        gadt = Path(td) / f"{name}.gadt"
        gadt.write_text(source, encoding="utf-8")
        row = {
            "program": name,
            "tier": "sprint",
            "flags_raw": " ".join(flags or []),
            "flags": list(flags or []),
            "tags": [],
            "note": "",
            "gadt_path": gadt,
        }
        return cs.run_one_program(
            row,
            probe_bin=PROBE_BIN,
            main_bin=MAIN_BIN,
            timeout_s=60,
            check_timeout_ms=60000,
            check_parity=True,
        )


def _has_git_commit(rev: str) -> bool:
    try:
        repo = cs.git_history_root(ROOT)
        proc = subprocess.run(
            ["git", "cat-file", "-e", f"{rev}^{{commit}}"],
            cwd=str(repo),
            capture_output=True,
            check=False,
        )
        return proc.returncode == 0
    except OSError:
        return False


class HistoricalAndManifestTests(unittest.TestCase):
    def test_history_is_read_from_the_source_tree_only_in_a_dune_sandbox(self) -> None:
        with tempfile.TemporaryDirectory(prefix="test_e1_root_") as td:
            top = Path(td).resolve()
            # A checkout may have the name that Dune gives its sandboxes.
            checkout, other = top / ".sandbox", top / "other"
            for repo in (checkout, other):
                subprocess.run(["git", "init", "-q", str(repo)], check=True)
            hidden = checkout / "_build" / ".sandbox"
            tree = hidden / "0" / "default"
            tree.mkdir(parents=True)
            (hidden / ".git").touch()
            for source_root, start, expected in (
                (checkout, tree, checkout),
                (checkout, checkout, checkout),
                (other, checkout, checkout),
            ):
                with (self.subTest(source_root=source_root, start=start),
                      mock.patch.dict(os.environ, {"DUNE_SOURCEROOT": str(source_root)})):
                    self.assertEqual(cs.git_history_root(start), expected)
            # What is not history stays in the sandbox.
            self.assertEqual(cs.git_repo_root(tree), hidden)

    def test_historical_counts_synthetic_repo(self) -> None:
        """Self-contained Git comparison test that runs even in shallow CI checkouts."""
        with tempfile.TemporaryDirectory(prefix="test_e1_git_") as td:
            repo = Path(td)
            env = {
                **os.environ,
                "GIT_AUTHOR_NAME": "test",
                "GIT_AUTHOR_EMAIL": "test@example.com",
                "GIT_COMMITTER_NAME": "test",
                "GIT_COMMITTER_EMAIL": "test@example.com",
            }

            def git(*args: str) -> str:
                p = subprocess.run(
                    ["git", *args],
                    cwd=str(repo),
                    env=env,
                    capture_output=True,
                    text=True,
                    check=True,
                )
                return p.stdout.strip()

            git("init")
            (repo / "examples").mkdir()
            (repo / "bench").mkdir()
            (repo / "examples" / "keep.gadt").write_text("let a = 1\n", encoding="utf-8")
            (repo / "examples" / "edit.gadt").write_text("let b = 1\n", encoding="utf-8")
            (repo / "examples" / "drop.gadt").write_text("let c = 1\n", encoding="utf-8")
            (repo / "bench" / "programs.tsv").write_text(
                "keep\tgadt\t\t\nedit\tgadt\t-full_annot\t\n", encoding="utf-8"
            )
            git("add", ".")
            git("commit", "-m", "hist")
            hist_rev = git("rev-parse", "HEAD")

            (repo / "examples" / "edit.gadt").write_text("let b = 2\n", encoding="utf-8")
            (repo / "examples" / "added.gadt").write_text("let d = 1\n", encoding="utf-8")
            (repo / "bench" / "programs.tsv").write_text(
                "keep\tgadt\t\t\t\nedit\tgadt\t\t\t\nadded\tsprint\t\t\t\n",
                encoding="utf-8",
            )
            git("add", ".")
            git("commit", "-m", "curr")
            curr_rev = git("rev-parse", "HEAD")

            rows = cs.load_validated_manifest(
                repo / "bench" / "programs.tsv", repo / "examples"
            )
            hist = cs.compute_historical_comparison(
                rows, historical_rev=hist_rev, corpus_rev=curr_rev, repo_root=repo
            )
            c = hist["counts"]
            self.assertEqual(c["historical_example_sources"], 3)
            self.assertEqual(c["historical_manifest_entries"], 2)
            self.assertEqual(c["current_manifest_entries"], 3)
            self.assertEqual(c["common_historical_sources_and_current_manifest"], 2)
            self.assertEqual(c["historical_sources_outside_current_manifest"], 1)
            self.assertEqual(c["current_manifest_absent_from_historical_sources"], 1)
            self.assertEqual(c["common_names_with_changed_source_blobs"], 1)
            self.assertEqual(c["historical_manifest_entries_with_changed_flags"], 1)
            self.assertEqual(c["historical_sources_without_historical_manifest_flags"], 1)

    def test_historical_counts_match_git_or_published(self) -> None:
        missing = [rev for rev in (cs.HISTORICAL_REV, cs.PINNED_CORPUS_REV)
                   if not _has_git_commit(rev)]
        if not missing:
            rows = cs.load_validated_manifest()
            hist = cs.compute_historical_comparison(rows)
        else:
            # CI fetches full history, so there the published copy must not stand in for Git.
            if os.environ.get("GITHUB_ACTIONS") == "true":
                self.fail(f"missing commits {', '.join(missing)}; CI's checkout must fetch them")
            pub = cs.DEFAULT_OUT_DIR / "historical_comparison.json"
            if not pub.is_file():
                self.skipTest("shallow checkout without historical_comparison.json")
            hist = json.loads(pub.read_text(encoding="utf-8"))
        c = hist["counts"]
        self.assertEqual(c["historical_example_sources"], 244)
        self.assertEqual(c["historical_manifest_entries"], 221)
        self.assertEqual(c["current_manifest_entries"], 250)
        self.assertEqual(c["common_historical_sources_and_current_manifest"], 225)
        self.assertEqual(c["historical_sources_outside_current_manifest"], 19)
        self.assertEqual(c["current_manifest_absent_from_historical_sources"], 25)
        self.assertEqual(c["common_names_with_changed_source_blobs"], 172)
        self.assertEqual(c["historical_manifest_entries_with_changed_flags"], 22)
        self.assertEqual(c["historical_sources_without_historical_manifest_flags"], 23)
        # Negative control: historical manifest (221) is NOT the 244 example files.
        self.assertNotEqual(
            c["historical_manifest_entries"], c["historical_example_sources"]
        )

    def test_missing_history_uses_published_counts_locally_and_fails_in_ci(self) -> None:
        # A SkipTest escaping here would report this test as skipped, not
        # failed, so each outcome is caught and compared.
        def outcome(github_actions: str) -> str:
            with mock.patch.dict(os.environ, {"GITHUB_ACTIONS": github_actions}):
                try:
                    self.test_historical_counts_match_git_or_published()
                except unittest.SkipTest:
                    return "skip"
                except AssertionError as e:
                    return str(e)
            return "returned"

        published = (cs.DEFAULT_OUT_DIR / "historical_comparison.json").is_file()
        with mock.patch(f"{__name__}._has_git_commit", return_value=False):
            self.assertIn("CI's checkout must fetch them", outcome("true"))
            self.assertEqual(outcome(""), "returned" if published else "skip")

    def test_fixture_blob_pin_rejects_modified_fixture(self) -> None:
        if not _has_git_commit(cs.PINNED_CORPUS_REV):
            # As above, CI must not skip.
            if os.environ.get("GITHUB_ACTIONS") == "true":
                self.fail(f"missing commit {cs.PINNED_CORPUS_REV}; CI's checkout must fetch it")
            self.skipTest("shallow checkout lacks pinned corpus commit")
        rows = cs.load_validated_manifest()
        first = dict(rows[0])
        with tempfile.TemporaryDirectory(prefix="test_e1_pin_") as td:
            tampered = Path(td) / f"{first['program']}.gadt"
            tampered.write_bytes(first["gadt_path"].read_bytes() + b"\n(* tampered *)\n")
            first["gadt_path"] = tampered
            with self.assertRaisesRegex(RuntimeError, "fixture blob mismatch"):
                cs.verify_corpus_pin(
                    cs.PINNED_MANIFEST, cs.PINNED_CORPUS_REV, [first]
                )

    def test_explicit_examples_dir_supplies_the_equality_fixtures(self) -> None:
        rows = cs.load_validated_manifest(examples_dir=ROOT / "examples")
        paths = {r["program"]: r["gadt_path"] for r in rows}
        for name in cs.PINNED_OVERRIDE_NAMES:
            self.assertEqual(paths[name], ROOT / "examples" / f"{name}.gadt")

    def test_manifest_fail_closed_controls(self) -> None:
        with tempfile.TemporaryDirectory(prefix="test_e1_manifest_") as td:
            ex = Path(td) / "examples"
            ex.mkdir()
            (ex / "a.gadt").write_text("let x = 1\n", encoding="utf-8")

            # 4 columns rejected
            bad4 = Path(td) / "bad4.tsv"
            bad4.write_text("a\tgadt\t\tnote\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                cs.load_validated_manifest(bad4, ex)

            # Duplicate row rejected
            dup = Path(td) / "dup.tsv"
            dup.write_text("a\tgadt\t\t\t\na\tgadt\t\t\t\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                cs.load_validated_manifest(dup, ex)

            # Unknown tier rejected
            bad_tier = Path(td) / "bad_tier.tsv"
            bad_tier.write_text("a\tunknown_tier\t\t\t\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                cs.load_validated_manifest(bad_tier, ex)

            # Missing fixture rejected
            missing = Path(td) / "missing.tsv"
            missing.write_text("absent\tgadt\t\t\t\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                cs.load_validated_manifest(missing, ex)

            # Unknown flag rejected
            bad_flag = Path(td) / "bad_flag.tsv"
            bad_flag.write_text("a\tgadt\t-not_a_real_flag\t\t\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                cs.load_validated_manifest(bad_flag, ex)

            # Shapes describe one search, so -auto becomes the settings that won.
            auto = Path(td) / "auto.tsv"
            auto.write_text("capped_pair\tsprint\t-auto\t\t\n", encoding="utf-8")
            (ex / "capped_pair.gadt").write_text("let x = 1\n", encoding="utf-8")
            (row,) = cs.load_validated_manifest(auto, ex)
            self.assertEqual(row["flags"], ["-iterations_timeout", "24"])
            auto.write_text("a\tgadt\t-auto\t\t\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                cs.load_validated_manifest(auto, ex)

            # Non-integer flag argument rejected
            bad_arg = Path(td) / "bad_arg.tsv"
            bad_arg.write_text("a\tgadt\t-iterations_timeout abc\t\t\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                cs.load_validated_manifest(bad_arg, ex)


class HandCalculationTests(unittest.TestCase):
    def test_pointwise_refine_hand_calculation(self) -> None:
        src = (ROOT / "examples" / "pointwise_refine.gadt").read_text(encoding="utf-8")
        rec = run_probe_on_source("pointwise_refine", src)
        self.assertEqual(rec["parity"]["status"], "exact_match")
        ds = cs.analyze_declarations(rec["shape"]["declarations"])
        by_name = {c["name"]: c for c in ds["constructor_details"]}
        self.assertEqual(by_name["D1"]["shared_type_vars"], 0)
        self.assertFalse(by_name["D1"]["compound_shared_type_var"])
        self.assertEqual(by_name["D1"]["max_type_index_depth"], 0)
        self.assertEqual(by_name["D2"]["shared_type_vars"], 1)
        self.assertTrue(by_name["D2"]["compound_shared_type_var"])
        self.assertEqual(by_name["D2"]["max_type_index_depth"], 1)
        self.assertEqual(ds["max_constructor_type_index_depth"], 1)

    def test_pointwise_zip2_simpler1_hand_calculation(self) -> None:
        src = (ROOT / "examples" / "pointwise_zip2_simpler1.gadt").read_text(
            encoding="utf-8"
        )
        rec = run_probe_on_source("pointwise_zip2_simpler1", src)
        self.assertEqual(rec["parity"]["status"], "exact_match")
        ds = cs.analyze_declarations(rec["shape"]["declarations"])
        by_name = {c["name"]: c for c in ds["constructor_details"]}
        self.assertEqual(by_name["Zero2"]["shared_type_vars"], 1)
        self.assertTrue(by_name["Zero2"]["compound_shared_type_var"])
        self.assertEqual(by_name["Zero2"]["max_type_index_depth"], 1)
        self.assertEqual(by_name["Succ2"]["shared_type_vars"], 1)
        self.assertTrue(by_name["Succ2"]["compound_shared_type_var"])
        # (c -> a) has depth 1; (List c -> b) has depth 2.
        self.assertEqual(by_name["Succ2"]["max_type_index_depth"], 2)
        self.assertEqual(ds["max_constructor_type_index_depth"], 2)

    def test_equational_reas_here_vs_same_and_simplify_merge(self) -> None:
        src = (ROOT / "examples" / "equational_reas.gadt").read_text(encoding="utf-8")
        rec = run_probe_on_source("equational_reas", src)
        self.assertEqual(rec["parity"]["status"], "exact_match")
        ds = cs.analyze_declarations(rec["shape"]["declarations"])
        by_name = {c["name"]: c for c in ds["constructor_details"]}
        # Both Here (Nearby (a, a)) and Same (∀a,b[a=b]. Meet (a, b)) reconstruct
        # to bare variable equality with depth 0 and 0 residual phi.
        for cname in ("Here", "Same"):
            self.assertEqual(by_name[cname]["shared_type_vars"], 1)
            self.assertFalse(by_name[cname]["compound_shared_type_var"])
            self.assertEqual(by_name[cname]["max_type_index_depth"], 0)
            self.assertEqual(by_name[cname]["residual_phi_count"], 0)
        # Synthesized Extype from `wander` is excluded from named_constructors.
        self.assertGreaterEqual(ds["extype_constructors"], 1)
        # walk has 7 pre-simplify branches merged to 6 by Infer.simplify.
        walk = rec["shape"]["items"][0]
        self.assertEqual(walk["name"], "walk")
        ana = cs.analyze_attempt(walk["first_attempt"], {"Place", "Nearby", "Meet"})
        self.assertEqual(ana["branch_counts"]["total"], 7)
        self.assertEqual(ana["post_simplify_branch_count"], 6)
        self.assertEqual(ana["merged_by_simplify"], 1)

    def test_example43_external_control(self) -> None:
        src = (ROOT / "jca" / "paper" / "programs" / "example43.gadt").read_text(
            encoding="utf-8"
        )
        rec = run_probe_on_source("example43", src)
        self.assertEqual(rec["parity"]["status"], "exact_match")
        ds = cs.analyze_declarations(rec["shape"]["declarations"])
        by_name = {c["name"]: c for c in ds["constructor_details"]}
        for cname in ("K1", "K2"):
            self.assertEqual(by_name[cname]["shared_type_vars"], 1)
            self.assertTrue(by_name[cname]["compound_shared_type_var"])
            self.assertEqual(by_name[cname]["max_type_index_depth"], 1)
        pick = rec["shape"]["items"][0]
        ana = cs.analyze_attempt(
            pick["first_attempt"], {"A", "B", "R", "F", "E", "T"}
        )
        # 4 normalized branches: 1 stub, 1 unconditional shape branch, 2 crossing cases.
        self.assertEqual(ana["branch_counts"]["total"], 4)
        self.assertEqual(ana["branch_counts"]["stubs"], 1)
        self.assertEqual(ana["branch_counts"]["counted_positive"], 3)
        self.assertEqual(ana["branch_counts"]["unconditional_fo"], 1)
        # Raw compiler prefix is EAEAE (5 blocks, 4 alt); effective JCAQP prefix is EAE (3 blocks, 2 alt).
        self.assertEqual(ana["raw_prefix"]["signature"], "EAEAE")
        self.assertEqual(ana["raw_prefix"]["alternations"], 4)
        self.assertEqual(ana["effective_prefix"]["signature"], "EAE")
        self.assertEqual(ana["effective_prefix"]["alternations"], 2)
        self.assertEqual(max(ana["unified_prem_index_depths"]), 1)

    def test_single_implication_direct_export_and_anchor_strip(self) -> None:
        # 1. Pure non-PVar top-level let pattern binding -> no PredVarU -> eligible_direct_strict.
        src_strict = (
            "datatype A\n"
            "datatype Box : type\n"
            "datacons Mk : ∀a. a ⟶ Box a\n"
            "external let make_box : Box A = \"()\"\n"
            "let Mk y = make_box\n"
        )
        rec_s = run_probe_on_source("strict_one", src_strict)
        self.assertEqual(rec_s["parity"]["status"], "exact_match")
        _, e2_s, _ = cs.summarize_program_result(rec_s, corpus_rev=cs.PINNED_CORPUS_REV)
        self.assertEqual(len(e2_s), 1)
        self.assertEqual(e2_s[0]["scope"], "definition")
        self.assertEqual(e2_s[0]["eligibility"], "eligible_direct_strict")
        self.assertEqual(e2_s[0]["e2_schema_version"], 2)
        self.assertEqual(e2_s[0]["omitted_stubs"], [])
        self.assertEqual(cs.validate_e2_record(e2_s[0]), [])

        # 2. Pure named value definition with one branch -> sole PredVarU anchor -> eligible_after_anchor_strip.
        src_anchor = (
            "datatype A\n"
            "datatype Box : type\n"
            "datacons Mk : ∀a. a ⟶ Box a\n"
            "let wrap x = Mk x\n"
        )
        rec_a = run_probe_on_source("anchor_one", src_anchor)
        self.assertEqual(rec_a["parity"]["status"], "exact_match")
        _, e2_a, _ = cs.summarize_program_result(rec_a, corpus_rev=cs.PINNED_CORPUS_REV)
        self.assertEqual(len(e2_a), 1)
        self.assertEqual(e2_a[0]["scope"], "definition")
        self.assertEqual(e2_a[0]["eligibility"], "eligible_after_anchor_strip")
        self.assertEqual(
            e2_a[0]["unsupported_reasons_strict"], ["premise_predvaru_anchor"]
        )
        self.assertEqual(e2_a[0]["unsupported_reasons_after_anchor_strip"], [])
        # Verify pred_u arg was remapped into instance-local term_graph node IDs.
        prem_pred_u = [
            a for a in e2_a[0]["non_equation_atoms"]["prem"] if a["k"] == "pred_u"
        ]
        self.assertEqual(len(prem_pred_u), 1)
        self.assertEqual(e2_a[0]["omitted_stubs"], [{
            "branch_index": 0, "pred_u_id": prem_pred_u[0]["id"], "arg_kind": "var",
            "var_id": 0, "quant": "exists", "fresh_outside_stubs": True,
        }])
        arg_node = e2_a[0]["term_graph"][prem_pred_u[0]["arg"]]
        self.assertEqual(arg_node["k"], "var")
        self.assertTrue(e2_a[0]["vars"][arg_node["var"]]["is_outer_anchor"])
        self.assertEqual(cs.validate_e2_record(e2_a[0]), [])

        # 3. Single-case GADT match -> 1 conditional + 1 unconditional shape branch -> one_conditional_with_shape.
        src_cond = (
            "datatype A\n"
            "datatype Box : type\n"
            "datacons Mk : ∀a. a ⟶ Box a\n"
            "let unbox = function Mk x -> x\n"
        )
        rec_c = run_probe_on_source("cond_shape_one", src_cond)
        self.assertEqual(rec_c["parity"]["status"], "exact_match")
        _, e2_c, _ = cs.summarize_program_result(rec_c, corpus_rev=cs.PINNED_CORPUS_REV)
        self.assertEqual(len(e2_c), 1)
        self.assertEqual(e2_c[0]["scope"], "one_conditional_with_shape")
        self.assertEqual(e2_c[0]["eligibility"], "requires_translation")
        self.assertGreaterEqual(len(e2_c[0]["premise_equations"]), 1)
        self.assertEqual(len(e2_c[0]["unconditional_shape_branches"]), 1)
        self.assertGreaterEqual(
            len(e2_c[0]["unconditional_shape_branches"][0]["conclusion_equations"]), 1
        )
        self.assertEqual(
            e2_c[0]["unsupported_reasons_after_anchor_strip"],
            ["unconditional_shape_branch"],
        )
        self.assertEqual(cs.validate_e2_record(e2_c[0]), [])

        # 4. Negative CFalse branch obligations are preserved in negative_branches.
        src_lh = (ROOT / "examples" / "list_head.gadt").read_text(encoding="utf-8")
        rec_lh = run_probe_on_source("list_head", src_lh)
        self.assertEqual(rec_lh["parity"]["status"], "exact_match")
        _, e2_lh, _ = cs.summarize_program_result(rec_lh, corpus_rev=cs.PINNED_CORPUS_REV)
        self.assertEqual(len(e2_lh), 1)
        self.assertIn("negative_cfalse_branch", e2_lh[0]["unsupported_reasons_after_anchor_strip"])
        self.assertEqual(len(e2_lh[0]["negative_branches"]), 1)
        self.assertGreaterEqual(len(e2_lh[0]["negative_branches"][0]["premise_equations"]), 1)
        self.assertEqual(cs.validate_e2_record(e2_lh[0]), [])

        # 5. Distinct shape-branch boundaries (extremum_split_live) and empty-conclusion
        #    premises (toplevel_pattern_hidden) are preserved individually.
        src_esl = (ROOT / "examples" / "extremum_split_live.gadt").read_text(encoding="utf-8")
        rec_esl = run_probe_on_source("extremum_split_live", src_esl)
        _, e2_esl, _ = cs.summarize_program_result(rec_esl, corpus_rev=cs.PINNED_CORPUS_REV)
        esl_f = [r for r in e2_esl if r["item_name"] == "f"][0]
        self.assertEqual(len(esl_f["unconditional_shape_branches"]), 2)
        prem_pred_counts = sorted(
            len([a for a in b["non_equation_atoms"]["prem"] if a["k"] == "pred_u"])
            for b in esl_f["unconditional_shape_branches"]
        )
        self.assertEqual(prem_pred_counts, [0, 1])
        self.assertEqual(cs.validate_e2_record(esl_f), [])

        src_tph = (ROOT / "examples" / "toplevel_pattern_hidden.gadt").read_text(encoding="utf-8")
        rec_tph = run_probe_on_source("toplevel_pattern_hidden", src_tph)
        _, e2_tph, _ = cs.summarize_program_result(rec_tph, corpus_rev=cs.PINNED_CORPUS_REV)
        tph_lohi = [r for r in e2_tph if r["item_name"] == "lo,hi"][0]
        self.assertEqual(len(tph_lohi["empty_conclusion_branches"]), 1)
        ebr = tph_lohi["empty_conclusion_branches"][0]
        self.assertTrue(
            ebr["premise_equations"] or ebr["non_equation_atoms"]["prem"]
        )
        self.assertEqual(cs.validate_e2_record(tph_lohi), [])

        # 6. Negative branch equations are classified (coherent_negative_guards -> non_type_equality).
        src_cng = (ROOT / "examples" / "coherent_negative_guards.gadt").read_text(encoding="utf-8")
        rec_cng = run_probe_on_source("coherent_negative_guards", src_cng)
        # Empty conclusions also carry non-type equalities. Leave the negative
        # branches as the only source of that refusal.
        isolated = copy.deepcopy(rec_cng)
        accept, = [item for item in isolated["shape"]["items"] if item["name"] == "accept"]
        for br in accept["first_attempt"]["pre_simplify_branches"]:
            if cs.classify_branch(br) == "empty_concl":
                br["prem"] = [atom for atom in br["prem"] if atom["k"] != "eqty"]
        _, e2_cng, _ = cs.summarize_program_result(isolated, corpus_rev=cs.PINNED_CORPUS_REV)
        cng_acc = [r for r in e2_cng if r["item_name"] == "accept"][0]
        self.assertIn("non_type_equality", cng_acc["unsupported_reasons_after_anchor_strip"])
        self.assertEqual(cs.validate_e2_record(cng_acc), [])

        # 7. Source written-scheme flags are distinct from solver_has_written_arg.
        src_wp = (ROOT / "examples" / "written_precondition.gadt").read_text(encoding="utf-8")
        rec_wp = run_probe_on_source("written_precondition", src_wp)
        _, e2_wp, _ = cs.summarize_program_result(rec_wp, corpus_rev=cs.PINNED_CORPUS_REV)
        wp_f = [r for r in e2_wp if r["item_name"] == "f"][0]
        self.assertTrue(wp_f["item_has_written"])
        self.assertTrue(wp_f["item_has_rigid_written"])
        self.assertFalse(wp_f["solver_has_written_arg"])


class NegativeControlsTests(unittest.TestCase):
    def test_stub_summary_uses_all_parent_branches(self) -> None:
        def pred(arg):
            return {"k": "pred_u", "id": 7, "arg": arg}

        var = {"k": "var", "v": 42}
        compound = {"k": "cons", "name": "Box", "args": [var]}
        attempt = {
            "prefix": [{"quant": "forall", "vars": [42]}],
            "pre_simplify_branches": [
                {"index": 0, "prem": [], "concl": [pred(var)]},
                {"index": 1, "prem": [], "concl": [pred(compound)]},
                {"index": 2, "prem": [pred(compound)], "concl": []},
            ],
        }
        self.assertEqual(cs.omitted_stubs(attempt), [
            {"branch_index": 0, "pred_u_id": 7, "arg_kind": "var",
             "var_id": 42, "quant": "forall", "fresh_outside_stubs": False},
            {"branch_index": 1, "pred_u_id": 7, "arg_kind": "cons",
             "var_id": None, "quant": None, "fresh_outside_stubs": None},
        ])

    def test_intra_index_repetition_is_not_cross_index_sharing(self) -> None:
        # Repeating `a` inside a SINGLE index position F(a, a) must NOT count as sharing.
        src = (
            "datatype F : type * type\n"
            "datatype T : type * type\n"
            "datacons OnlyIntra : ∀a, b. T (F (a, a), b)\n"
            "let x = OnlyIntra\n"
        )
        rec = run_probe_on_source("intra_only", src)
        ds = cs.analyze_declarations(rec["shape"]["declarations"])
        by_name = {c["name"]: c for c in ds["constructor_details"]}
        self.assertEqual(by_name["OnlyIntra"]["shared_vars_any"], 0)
        self.assertEqual(by_name["OnlyIntra"]["shared_type_vars"], 0)
        self.assertFalse(by_name["OnlyIntra"]["compound_shared_type_var"])
        self.assertEqual(by_name["OnlyIntra"]["max_type_index_depth"], 1)

    def test_connected_component_does_not_split_joined_degree_one_var(self) -> None:
        # Branch 0 mentions {v0, v1}; Branch 1 mentions {v0, v2}; Branch 2 mentions {v3}.
        # v1 and v2 have degree 1, yet belong to a 2-branch component -> NOT exported as 1-branch.
        # Only Branch 2 is a 1-branch component.
        def eq(v_l: int, v_r: int) -> dict:
            return {
                "k": "eqty",
                "lhs_sort": "type",
                "rhs_sort": "type",
                "lhs": {"k": "var", "v": v_l},
                "rhs": {"k": "var", "v": v_r},
            }

        brs = [
            {"index": 0, "prem": [], "concl": [eq(0, 1)]},
            {"index": 1, "prem": [], "concl": [eq(0, 2)]},
            {"index": 2, "prem": [], "concl": [eq(3, 3)]},
        ]
        comps = cs.connected_components_of_branches(brs)
        self.assertEqual([[b["index"] for b in c] for c in comps], [[0, 1], [2]])

    def test_fragment_exclusions_negative_controls(self) -> None:
        # Build synthetic base 1-implication attempt and inject each unsupported fragment.
        base_attempt = {
            "vars": [
                {"id": 0, "kind": "VNam", "raw": "a", "sort": "type", "label": "a"},
                {"id": 1, "kind": "VNam", "raw": "b", "sort": "type", "label": "b"},
            ],
            "prefix": [{"quant": "exists", "vars": [0, 1]}],
            "rigid_params": [],
            "has_written_contract": False,
            "written_pred_id": None,
            "new_ex_types": [],
            "allow_dead": False,
            "check_only_count": 0,
            "normalize_error": None,
            "pre_simplify_branches": [
                {
                    "index": 0,
                    "prem": [],
                    "concl": [
                        {
                            "k": "eqty",
                            "lhs_sort": "type",
                            "rhs_sort": "type",
                            "lhs": {"k": "var", "v": 0},
                            "rhs": {"k": "var", "v": 1},
                        }
                    ],
                }
            ],
            "pre_simplify_summary": None,
            "post_simplify_branch_count": 1,
            "post_simplify_summary": None,
        }
        item = {
            "ordinal": 0,
            "name": "f",
            "kind": "let_pat",
            "loc": {"start": {"line": 1, "col": 0, "offset": 0}, "end": {"line": 1, "col": 1, "offset": 1}},
        }

        def check_case(mutator, expected_reason: str) -> None:
            att = copy.deepcopy(base_attempt)
            mutator(att)
            ana = cs.analyze_attempt(att, set())
            br = att["pre_simplify_branches"][0]
            rec = cs.build_e2_record(
                program="synth",
                tier="sprint",
                item=item,
                attempt=att,
                attempt_analysis=ana,
                decls=None,
                branch=br,
                scope="definition",
                corpus_rev=cs.PINNED_CORPUS_REV,
            )
            self.assertEqual(rec["eligibility"], "requires_translation")
            self.assertIn(expected_reason, rec["unsupported_reasons_after_anchor_strip"])

        # 1. Alien numeric atom
        check_case(
            lambda a: a["pre_simplify_branches"][0]["concl"].append(
                {"k": "alien_atom", "sort": "num", "vars": [], "text": "0 <= 1"}
            ),
            "alien_atom",
        )
        # 2. Alien subterm disguised inside Eqty
        check_case(
            lambda a: a["pre_simplify_branches"][0]["concl"].append(
                {
                    "k": "eqty",
                    "lhs_sort": "type",
                    "rhs_sort": "type",
                    "lhs": {
                        "k": "cons",
                        "name": "Integer",
                        "args": [{"k": "alien", "sort": "num", "vars": [], "text": "0"}],
                    },
                    "rhs": {"k": "var", "v": 0},
                }
            ),
            "alien_subterm",
        )
        # 3. Recursive PredVarU in conclusion
        check_case(
            lambda a: a["pre_simplify_branches"][0]["concl"].append(
                {"k": "pred_u", "id": 1, "arg": {"k": "var", "v": 0}}
            ),
            "recursive_or_so_pred_concl",
        )
        # 4. Postcondition PredVarB
        check_case(
            lambda a: a["pre_simplify_branches"][0]["concl"].append(
                {
                    "k": "pred_b",
                    "id": 2,
                    "arg": {"k": "var", "v": 0},
                    "param": {"k": "var", "v": 1},
                }
            ),
            "postcond_predvarb",
        )
        # 5. NotEx atom
        check_case(
            lambda a: a["pre_simplify_branches"][0]["concl"].append(
                {"k": "notex", "arg": {"k": "var", "v": 0}}
            ),
            "notex_atom",
        )
        # 6. RetType atom
        check_case(
            lambda a: a["pre_simplify_branches"][0]["concl"].append(
                {
                    "k": "rettype",
                    "lhs": {"k": "var", "v": 0},
                    "rhs": {"k": "var", "v": 1},
                }
            ),
            "rettype_atom",
        )
        # 7. Negative CFalse branch in parent definition
        check_case(
            lambda a: a["pre_simplify_branches"].append(
                {"index": 1, "prem": [], "concl": [{"k": "cfalse"}]}
            ),
            "negative_cfalse_branch",
        )
        # 8. Unbound variable
        def add_unbound(a):
            a["vars"].append(
                {"id": 2, "kind": "VNam", "raw": "c", "sort": "type", "label": "c"}
            )
            a["pre_simplify_branches"][0]["concl"][0]["rhs"] = {"k": "var", "v": 2}

        check_case(add_unbound, "unbound_variable")

    def test_validate_e2_record_rejects_corrupted_graphs(self) -> None:
        valid = {
            "eligibility": "eligible_direct_strict",
            "vars": [{"id": 0, "sort": "type"}],
            "instance_prefix_raw": [{"quant": "exists", "vars": [0]}],
            "signature": [
                {"id": 0, "symbol": "A", "arity": 0, "kind": "datatype"},
                {"id": 1, "symbol": "F", "arity": 1, "kind": "datatype"},
            ],
            "term_graph": [
                {"id": 0, "k": "var", "var": 0},
                {"id": 1, "k": "app", "symbol": 0, "args": []},
            ],
            "premise_equations": [],
            "conclusion_equations": [{"lhs": 0, "rhs": 1}],
        }
        self.assertEqual(cs.validate_e2_record(valid), [])

        # Dangling binder
        bad = copy.deepcopy(valid)
        bad["instance_prefix_raw"] = [{"quant": "exists", "vars": [9]}]
        self.assertTrue(cs.validate_e2_record(bad))

        # Cyclic term graph
        bad = copy.deepcopy(valid)
        bad["term_graph"].append({"id": 2, "k": "app", "symbol": 1, "args": [2]})
        self.assertTrue(cs.validate_e2_record(bad))

        # Arity mismatch
        bad = copy.deepcopy(valid)
        bad["term_graph"].append({"id": 2, "k": "app", "symbol": 1, "args": []})
        self.assertTrue(cs.validate_e2_record(bad))

        # Missing nullary constant on eligible record
        bad = copy.deepcopy(valid)
        bad["signature"] = [{"id": 1, "symbol": "F", "arity": 1, "kind": "datatype"}]
        bad["term_graph"] = [{"id": 0, "k": "var", "var": 0}]
        bad["conclusion_equations"] = [{"lhs": 0, "rhs": 0}]
        self.assertTrue(cs.validate_e2_record(bad))

        # Unremapped / dangling non-equation atom node rejected
        bad = copy.deepcopy(valid)
        bad["non_equation_atoms"] = {
            "prem": [{"k": "pred_u", "id": 1, "arg": {"k": "var", "v": 0}}]
        }
        self.assertTrue(cs.validate_e2_record(bad))

    def test_reflexive_premise_mgu_is_counted_as_unifiable(self) -> None:
        att = {
            "vars": [
                {"id": 0, "kind": "VNam", "raw": "a", "sort": "type", "label": "a"},
            ],
            "prefix": [{"quant": "exists", "vars": [0]}],
            "rigid_params": [],
            "has_written_contract": False,
            "written_pred_id": None,
            "new_ex_types": [],
            "allow_dead": False,
            "check_only_count": 0,
            "normalize_error": None,
            "pre_simplify_branches": [
                {
                    "index": 0,
                    "prem": [
                        {
                            "k": "eqty",
                            "lhs_sort": "type",
                            "rhs_sort": "type",
                            "lhs": {"k": "var", "v": 0},
                            "rhs": {"k": "var", "v": 0},
                        }
                    ],
                    "concl": [
                        {
                            "k": "eqty",
                            "lhs_sort": "type",
                            "rhs_sort": "type",
                            "lhs": {"k": "var", "v": 0},
                            "rhs": {"k": "var", "v": 0},
                        }
                    ],
                }
            ],
            "pre_simplify_summary": None,
            "post_simplify_branch_count": 1,
            "post_simplify_summary": None,
        }
        ana = cs.analyze_attempt(att, set())
        self.assertEqual(ana["raw_prem_type_eq_depths"], [0])
        self.assertEqual(ana["unified_prem_term_depths"], [0])

    def test_unusable_time_limits_are_refused(self) -> None:
        for option, message in (
            ("--timeout=-1", "argument --timeout: not a positive whole number of seconds: '-1'"),
            ("--timeout=0", "argument --timeout: not a positive whole number of seconds: '0'"),
            ("--check-timeout=-1", "--check-timeout must be non-negative"),
        ):
            stderr = io.StringIO()
            with self.subTest(option=option), mock.patch.object(cs, "run_corpus") as run_corpus, \
                 redirect_stderr(stderr), self.assertRaises(SystemExit) as refused:
                cs.main([option])
            self.assertEqual(refused.exception.code, 2)
            self.assertIn(message, stderr.getvalue())
            run_corpus.assert_not_called()


class CompilerParitySpotTests(unittest.TestCase):
    def test_regeneration_preserves_overrides(self) -> None:
        with tempfile.TemporaryDirectory(prefix="E1 user's inputs ") as td:
            root = Path(td).resolve()
            probe = root / "old probe"
            main = root / "old main"
            shutil.copy(PROBE_BIN, probe)
            shutil.copy(MAIN_BIN, main)
            manifest = root / "manifest.tsv"
            manifest.write_text("sample\tgadt\t\t\t\n", encoding="utf-8")
            (root / "sample.gadt").write_text("let f = (1, 2)\n", encoding="utf-8")
            args = cs.build_parser().parse_args([
                "--probe-bin", str(probe), "--main-bin", str(main), "--parity",
                "--manifest", str(manifest), "--examples-dir", str(root),
                "--out-dir", str(root / "results"), "--only", "sample",
                "--no-verify-pin", "--jobs", "2", "--check-timeout", "45000", "--timeout", "60",
            ])
            # The one-row fixture has no historical population to reconcile.
            with mock.patch.object(cs, "git_output", return_value="a" * 40), \
                 mock.patch.object(cs, "compute_historical_comparison", return_value={"counts": {}}):
                cs.run_corpus(args)
            out = Path(args.out_dir)
            info = json.loads((out / "provenance.json").read_text(encoding="utf-8"))
            summary = json.loads((out / "summary.json").read_text(encoding="utf-8"))
            self.assertEqual(summary["provenance"], info)
            cmd = shlex.split(info["regeneration_command"])
            self.assertEqual(cmd[:2], ["python3", "bench/constraint_shapes.py"])
            self.assertEqual(cs.build_parser().parse_args(cmd[2:]), args)
            self.assertEqual(info["examples_dir"], str(root))
            self.assertEqual(info["extractor_rev"], "a" * 40)
            for field, binary in (("probe_bin", probe), ("main_bin", main)):
                self.assertEqual(info[field]["path"], str(binary))
                self.assertEqual(info[field]["sha256"], evaluate.file_sha256(binary))

    def test_regeneration_records_every_flag(self) -> None:
        recorded_flags.check_flags_recorded(
            self, cs.build_parser(), cs.regeneration_command, "bench/constraint_shapes.py",
            read_only_with={"--main-bin": ["--parity"]},
            not_replayed={
                "--help",  # exits before a run
                "--verify-pin",  # restates the default; the command records --no-verify-pin
            },
        )

    def test_a_replay_builds_the_executables_the_run_built(self) -> None:
        parser = cs.build_parser()
        for words, targets in (
            ([], ["src/ShapeProbe.exe"]),
            (["--main-bin", "unused"], ["src/ShapeProbe.exe"]),
            (["--parity"], ["src/ShapeProbe.exe", "src/Main.exe"]),
            (["--parity", "--probe-bin", str(PROBE_BIN)], ["src/Main.exe"]),
            (["--parity", "--main-bin", str(MAIN_BIN)], ["src/ShapeProbe.exe"]),
            (["--parity", "--probe-bin", str(PROBE_BIN), "--main-bin", str(MAIN_BIN)], []),
        ):
            with self.subTest(words=words):
                args = parser.parse_args(words)
                cmd = shlex.split(cs.regeneration_command(args))
                self.assertEqual(cmd[:2], ["python3", "bench/constraint_shapes.py"])
                for run in args, parser.parse_args(cmd[2:]):
                    with mock.patch.object(evaluate, "dune_build") as build:
                        cs.build_default_binaries(run)
                    self.assertEqual([call.args for call in build.call_args_list],
                                     [tuple(targets)] if targets else [])

    def test_parity_on_diverse_fixtures(self) -> None:
        manifest = {r["program"]: r for r in cs.load_validated_manifest()}
        for name in (
            "liquid_quicksort",       # untranslated parse error
            "diverging_result",       # post-solve value restriction rejection (#261)
            "pointwise_zip2_harder",  # pre-inference value restriction rejection (#261)
            "affine_cyclic_values",   # direct cycle proposal
            "erased_interval",        # search rejection (#38)
            "guard_kills_sibling_arm",  # -allow_dead_code flag
        ):
            rec = cs.run_one_program(
                manifest[name],
                probe_bin=PROBE_BIN,
                main_bin=MAIN_BIN,
                timeout_s=60,
                check_timeout_ms=60000,
                check_parity=True,
            )
            self.assertEqual(
                rec["parity"]["status"],
                "exact_match",
                f"parity mismatch on {name}: {rec['parity']}",
            )
            csv_row, _, _ = cs.summarize_program_result(
                rec, corpus_rev=cs.PINNED_CORPUS_REV
            )
            if name == "liquid_quicksort":
                self.assertEqual(rec["probe_run"]["outcome"], "parse_error")
                self.assertEqual(csv_row["extraction_status"], "parse_error")
                self.assertIsNotNone(rec["shape"])
            elif name == "diverging_result":
                self.assertEqual(rec["probe_run"]["outcome"], "value_restriction")
                self.assertEqual(
                    csv_row["extraction_status"], "post_solve_value_restriction"
                )
            elif name == "pointwise_zip2_harder":
                self.assertEqual(rec["probe_run"]["outcome"], "value_restriction")
                self.assertEqual(
                    csv_row["extraction_status"], "pre_inference_value_restriction"
                )


class PublishedArtifactConsistencyTests(unittest.TestCase):
    def test_published_artifacts_when_present(self) -> None:
        out_dir = cs.DEFAULT_OUT_DIR
        summary_path = out_dir / "summary.json"
        if not summary_path.is_file():
            self.skipTest("published E1 artifacts not generated yet")
        summary = json.loads(summary_path.read_text(encoding="utf-8"))
        manifest = cs.load_validated_manifest()
        self.assertEqual(summary["programs"]["total"], len(manifest))

        with open(out_dir / "programs.csv", encoding="utf-8", newline="") as f:
            csv_rows = list(csv.DictReader(f))
        self.assertEqual(len(csv_rows), len(manifest))
        self.assertEqual(
            [r["program"] for r in csv_rows], [r["program"] for r in manifest]
        )

        # Independently verify fixture SHA-256s and E2 record validity.
        for csv_r, man_r in zip(csv_rows, manifest):
            expected_sha = evaluate.file_sha256(man_r["gadt_path"])
            self.assertEqual(csv_r["fixture_sha256"], expected_sha)

        e2_path = out_dir / "e2_one_implication.jsonl"
        e2_lines = [
            json.loads(line)
            for line in e2_path.read_text(encoding="utf-8").splitlines()
            if line.strip()
        ]
        self.assertEqual(len(e2_lines), summary["e2_export"]["total_records"])
        seen_ids: set[str] = set()
        for rec in e2_lines:
            self.assertNotIn(rec["id"], seen_ids)
            seen_ids.add(rec["id"])
            self.assertEqual(cs.validate_e2_record(rec), [])


class CommandLineTests(unittest.TestCase):
    """The binaries come from options, and positional words stay unittest's test names (#958)."""

    TWO_TESTS = [
        "NegativeControlsTests.test_intra_index_repetition_is_not_cross_index_sharing",
        "NegativeControlsTests.test_connected_component_does_not_split_joined_degree_one_var",
    ]

    def test_cli_options_name_binaries_and_keep_test_names(self) -> None:
        probe, main, rest = parse_cli(
            ["prog", "--probe-bin", "a/probe", "--main-bin=b/main", *self.TWO_TESTS]
        )
        self.assertEqual((probe, main), (Path("a/probe").resolve(), Path("b/main").resolve()))
        self.assertEqual(rest, ["prog", *self.TWO_TESTS])

    def test_cli_two_test_names_alone_keep_the_default_binaries(self) -> None:
        self.assertEqual(
            parse_cli(["prog", *self.TWO_TESTS]),
            (PROBE_BIN.resolve(), MAIN_BIN.resolve(), ["prog", *self.TWO_TESTS]),
        )

    def test_cli_unittest_options_pass_through_in_order(self) -> None:
        _, _, rest = parse_cli(
            ["prog", "-v", "-k", "pat", "--probe-bin", "p", "--durations", "3", "--probe", "x"]
        )
        self.assertEqual(rest, ["prog", "-v", "-k", "pat", "--durations", "3", "--probe", "x"])

    def test_cli_runs_two_named_tests_with_the_named_binaries(self) -> None:
        # The first named test runs ShapeProbe and Main; the second reads no binary.
        with tempfile.TemporaryDirectory(prefix="test_e1_cli_") as td:
            probe, main = Path(td, "probe"), Path(td, "main")
            markers = [write_wrapper(probe, PROBE_BIN.resolve()),
                       write_wrapper(main, MAIN_BIN.resolve())]
            good = run_suite(__file__, "--probe-bin", str(probe), "--main-bin", str(main),
                             "-v", *self.TWO_TESTS)
            self.assertEqual(good.returncode, 0, good.stderr[-2000:])
            self.assertIn("Ran 2 tests", good.stderr)
            for name in self.TWO_TESTS:
                self.assertIn(name.split(".")[1], good.stderr)
            for ran in markers:
                self.assertTrue(ran.exists(), f"the suite ran another binary: no {ran.name}")
            missing = Path(td).resolve() / "no-such-probe"
            bad = run_suite(__file__, "--probe-bin", str(missing), "--main-bin", str(MAIN_BIN),
                            "-v", *self.TWO_TESTS)
        self.assertNotEqual(bad.returncode, 0, bad.stderr[-2000:])
        self.assertIn("Ran 2 tests", bad.stderr)
        self.assertIn("test_intra_index_repetition_is_not_cross_index_sharing", bad.stderr)
        self.assertIn(str(missing), bad.stderr)


if __name__ == "__main__":
    PROBE_BIN, MAIN_BIN, unittest_argv = parse_cli(sys.argv)
    unittest.main(argv=unittest_argv)

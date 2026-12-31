#!/usr/bin/env python3
"""Unit, reconciliation, stub-check, validation, and negative-control tests for FSCD E2 (#689).

Usage: python3 -B bench/test_certificate_search.py [--probe-bin PATH] [unittest arguments...]. The
option names the ShapeProbe executable; without it, SHAPE_PROBE_BIN does, or else the built one.
"""

from __future__ import annotations

from contextlib import redirect_stderr
import copy
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock
from urllib.parse import unquote

BENCH_DIR = Path(__file__).resolve().parent
ROOT = BENCH_DIR.parent
if str(BENCH_DIR) not in sys.path:
    sys.path.insert(0, str(BENCH_DIR))

import certificate_search as e2  # noqa: E402
import constraint_shapes as cs  # noqa: E402
import recorded_flags  # noqa: E402
from suite_options import run_suite, take_binaries, write_wrapper  # noqa: E402

PROBE_BIN = Path(os.environ.get("SHAPE_PROBE_BIN", str(cs.DEFAULT_PROBE_BIN)))
RUN_LEAN_REPLAY = os.environ.get("E2_LEAN_REPLAY", "0") == "1"


def setUpModule() -> None:
    if RUN_LEAN_REPLAY and not e2.DEFAULT_LEAN_DIR.is_dir():
        raise RuntimeError(
            f"E2_LEAN_REPLAY=1 needs the Lean project, and {e2.DEFAULT_LEAN_DIR} is absent. Dune "
            "runs this suite in a sandbox without it, so run the suite from the source tree, as "
            "bench/README.md shows."
        )


def _load_e1_records() -> tuple[list[dict], dict[str, dict]]:
    e1 = e2.load_and_reconcile_e1(verify_pin=False)
    recs = e1["records"]
    return recs, {r["id"]: r for r in recs}


class ArtifactReconciliationTests(unittest.TestCase):
    def test_pinned_examples_and_explicit_override(self) -> None:
        parser = e2.build_arg_parser()
        self.assertIsNone(parser.parse_args(["--verify-pin"]).examples_dir)
        pinned = e2.load_and_reconcile_e1()["manifest_by_program"]
        live_dir = ROOT / "examples"
        live = e2.load_and_reconcile_e1(examples_dir=live_dir)["manifest_by_program"]
        for name in cs.PINNED_OVERRIDE_NAMES:
            self.assertEqual(
                pinned[name]["gadt_path"], cs.PINNED_EXAMPLE_OVERRIDES / f"{name}.gadt"
            )
            self.assertEqual(live[name]["gadt_path"], live_dir / f"{name}.gadt")

    def test_committed_artifacts_reconcile_with_e1_and_manifest(self) -> None:
        e1 = e2.load_and_reconcile_e1(verify_pin=False)
        recs = e1["records"]
        self.assertEqual(len(recs), 189)
        self.assertEqual(len(e1["manifest_rows"]), 250)

        out_dir = e2.DEFAULT_OUT_DIR
        summary = json.loads((out_dir / "summary.json").read_text(encoding="utf-8"))
        provenance = json.loads((out_dir / "provenance.json").read_text(encoding="utf-8"))
        controls = json.loads((out_dir / "controls.json").read_text(encoding="utf-8"))
        results = [
            json.loads(line)
            for line in (out_dir / "results.jsonl").read_text(encoding="utf-8").splitlines()
            if line.strip()
        ]

        # Exact 1-to-1 ordered reconciliation with E1.
        self.assertEqual(len(results), 189)
        self.assertEqual([r["id"] for r in results], [r["id"] for r in recs])

        # Reconcile both E1 (1/11/177) and E2 (1/11/6/171) partitions.
        self.assertEqual(
            summary["e1_eligibility_counts"],
            {
                "eligible_after_anchor_strip": 11,
                "eligible_direct_strict": 1,
                "requires_translation": 177,
            },
        )
        self.assertEqual(
            summary["e2_qualification_counts"],
            {
                "anchor_stripped": 11,
                "direct_strict": 1,
                "excluded": 171,
                "two_row_data_shape": 6,
            },
        )
        self.assertEqual(
            summary["verdicts"],
            {"excluded": 171, "limit": 0, "negative": 0, "witness": 18},
        )
        self.assertEqual(sum(summary["verdicts"].values()), 189)
        self.assertEqual(summary["manifest_programs_reconciled"], 250)

        # Certificate stats and Lean replay flags.
        one_stats = summary["one_implication_certificate_stats"]
        self.assertEqual(one_stats["count"], 12)
        self.assertEqual(one_stats["total_coordinates"], 63)
        self.assertEqual(one_stats["total_conclusion_equations"], 54)
        self.assertEqual(one_stats["distinct_programs"], 10)
        self.assertTrue(one_stats["all_within_K"])
        self.assertTrue(one_stats["all_lean_dag_checked"])

        two_stats = summary["two_row_family_stats"]
        self.assertEqual(two_stats["count"], 6)
        self.assertTrue(two_stats["all_lean_family_verified"])

        # Provenance pins.
        self.assertEqual(provenance["e1_jsonl_sha256"], e2.PINNED_E1_JSONL_SHA256)
        self.assertEqual(provenance["manifest_sha256"], e1["manifest_sha256"])
        self.assertTrue(provenance["stubs_verified"])
        self.assertEqual(provenance["stubs_verified_count"], 17)
        self.assertTrue(provenance["lean_replayed"])

        # All controls recorded and passed (0 skipped, 0 failed in committed Lean run).
        self.assertGreaterEqual(len(controls), 17)
        self.assertEqual(summary["controls"]["skipped"], 0)
        self.assertEqual(summary["controls"]["failed"], [])
        self.assertEqual(summary["controls"]["executed"], len(controls))
        self.assertTrue(all(c["status"] == "passed" and c["passed"] is True for c in controls))

    def test_published_manifests_have_the_recorded_hashes(self) -> None:
        # bench/programs.tsv changes with the suite, so a hash recorded beside that name goes stale.
        for out_dir in (e2.DEFAULT_E1_DIR, e2.DEFAULT_OUT_DIR):
            with self.subTest(artifact=out_dir.name):
                prov = json.loads((out_dir / "provenance.json").read_text(encoding="utf-8"))
                data = (ROOT / prov["manifest_path"]).read_bytes()
                sha256 = hashlib.sha256(data).hexdigest()
                blob = hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()
                self.assertEqual(prov["manifest_sha256"], sha256)
                self.assertEqual(prov["manifest_git_blob"], blob)
                self.assertIn(
                    f"- **Manifest**: `{prov['manifest_path']}` "
                    f"(Git blob `{blob}`, SHA-256 `{sha256}`)",
                    (out_dir / "README.md").read_text(encoding="utf-8"),
                )
        # E1's summary repeats its provenance.
        e1_dir = e2.DEFAULT_E1_DIR
        summary = json.loads((e1_dir / "summary.json").read_text(encoding="utf-8"))
        provenance = json.loads((e1_dir / "provenance.json").read_text(encoding="utf-8"))
        self.assertEqual(summary["provenance"], provenance)

    def test_disk_replay_validates_all_18_saved_witnesses(self) -> None:
        res = e2.replay_saved_results(use_lean=RUN_LEAN_REPLAY)
        self.assertEqual(res["rows_checked"], 189)
        self.assertFalse(res["stubs_verified"])
        self.assertEqual(res["stub_source"], "unchecked")
        self.assertEqual(res["witnesses_replayed"], 18)

    def test_disk_replay_rejects_inconsistent_and_unknown_verdicts(self) -> None:
        with tempfile.TemporaryDirectory(prefix="test_e2_replay_bad_") as td:
            out_copy = Path(td) / "out"
            shutil.copytree(
                e2.DEFAULT_OUT_DIR, out_copy, copy_function=shutil.copyfile
            )
            rpath = out_copy / "results.jsonl"
            spath = out_copy / "summary.json"
            orig_rows = [
                json.loads(line)
                for line in rpath.read_text(encoding="utf-8").splitlines()
                if line.strip()
            ]
            orig_summary = json.loads(spath.read_text(encoding="utf-8"))
            excl_idx = next(
                i for i, r in enumerate(orig_rows) if r["verdict"] == "excluded"
            )
            wit_idx = next(
                i for i, r in enumerate(orig_rows) if r["verdict"] == "witness"
            )

            # Remove summary.json for the three per-row verdict controls so summary
            # reconciliation cannot mask the per-row guard under test.
            spath.unlink()

            # 1. Unknown verdict string -> must trigger the unknown-verdict guard.
            bad1 = copy.deepcopy(orig_rows)
            bad1[excl_idx]["verdict"] = "bogus"
            rpath.write_text(
                "".join(e2.canonical_json(r) + "\n" for r in bad1), encoding="utf-8"
            )
            with self.assertRaisesRegex(ValueError, "unknown saved verdict"):
                e2.replay_saved_results(out_dir=out_copy, use_lean=False)

            # 2. Unqualified row marked negative -> must trigger the unqualified-verdict guard.
            bad2 = copy.deepcopy(orig_rows)
            bad2[excl_idx]["verdict"] = "negative"
            bad2[excl_idx]["decisive_check"] = "JCA.Decision.Syntax.Problem.solve == .no"
            rpath.write_text(
                "".join(e2.canonical_json(r) + "\n" for r in bad2), encoding="utf-8"
            )
            with self.assertRaisesRegex(
                ValueError, "unqualified record has non-excluded verdict"
            ):
                e2.replay_saved_results(out_dir=out_copy, use_lean=False)

            # 3. Qualified row marked negative without decisive_check -> must trigger decisive_check guard.
            bad3 = copy.deepcopy(orig_rows)
            bad3[wit_idx]["verdict"] = "negative"
            bad3[wit_idx].pop("witness", None)
            rpath.write_text(
                "".join(e2.canonical_json(r) + "\n" for r in bad3), encoding="utf-8"
            )
            with self.assertRaisesRegex(
                ValueError, "negative verdict lacks Lean Problem.solve == .no decisive_check"
            ):
                e2.replay_saved_results(out_dir=out_copy, use_lean=False)

            # 4. Dedicated summary.json verdict-count mismatch guard (with valid rows).
            rpath.write_text(
                "".join(e2.canonical_json(r) + "\n" for r in orig_rows), encoding="utf-8"
            )
            bad_sum = copy.deepcopy(orig_summary)
            bad_sum["verdicts"]["witness"] -= 1
            bad_sum["verdicts"]["limit"] += 1
            spath.write_text(json.dumps(bad_sum), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "summary.json verdicts"):
                e2.replay_saved_results(out_dir=out_copy, use_lean=False)

    def test_committed_readme_is_what_the_generator_writes(self) -> None:
        out_dir = e2.DEFAULT_OUT_DIR
        summary, provenance, controls = (
            json.loads((out_dir / name).read_text(encoding="utf-8"))
            for name in ("summary.json", "provenance.json", "controls.json")
        )
        # Decode the bytes directly: read_text would hide a changed line ending.
        committed = (out_dir / "README.md").read_bytes().decode("utf-8")
        self.assertMultiLineEqual(
            e2.render_readme(summary, provenance, controls), committed
        )

    def test_readme_links_to_the_export_from_another_out_dir(self) -> None:
        with tempfile.TemporaryDirectory(prefix="test_e2_readme_link_") as td:
            root = Path(td).resolve()
            out_dir = root / "out"
            # Each of these characters breaks or redirects an unencoded link.
            e1_dir = root / "e1 a)b#c?d%20e"
            shutil.copytree(e2.DEFAULT_E1_DIR, e1_dir, copy_function=shutil.copyfile)
            e2.run_all(
                e2.build_arg_parser().parse_args(
                    ["--e1-dir", str(e1_dir), "--out-dir", str(out_dir)]
                )
            )
            md = (out_dir / "README.md").read_text(encoding="utf-8")
            links = re.findall(r"\]\(([^()\s]*/e2_one_implication\.jsonl)\)", md)
            self.assertEqual(
                links, ["../e1%20a%29b%23c%3Fd%2520e/e2_one_implication.jsonl"]
            )
            self.assertTrue(
                (out_dir / unquote(links[0])).samefile(
                    e1_dir / "e2_one_implication.jsonl"
                )
            )

    def test_render_readme_respects_budget_stops(self) -> None:
        out_dir = e2.DEFAULT_OUT_DIR
        summary = json.loads((out_dir / "summary.json").read_text(encoding="utf-8"))
        provenance = json.loads((out_dir / "provenance.json").read_text(encoding="utf-8"))
        controls = json.loads((out_dir / "controls.json").read_text(encoding="utf-8"))

        # Simulate one budget-stopped row in the one-implication group (diverge)
        # and one in the two-row family group (rx).
        mod = copy.deepcopy(summary)
        mod["verdicts"]["witness"] -= 2
        mod["verdicts"]["limit"] += 2
        mod["verdicts_by_qualification"]["anchor_stripped"]["witness"] -= 1
        mod["verdicts_by_qualification"]["anchor_stripped"]["limit"] = 1
        mod["verdicts_by_qualification"]["two_row_data_shape"]["witness"] -= 1
        mod["verdicts_by_qualification"]["two_row_data_shape"]["limit"] = 1

        one_s = mod["one_implication_certificate_stats"]
        one_s["count"] -= 1
        one_s["witness_ids"].remove("diverging_result::item1:diverge::def")
        one_s["limit_ids"] = ["diverging_result::item1:diverge::def"]

        two_s = mod["two_row_family_stats"]
        two_s["count"] -= 1
        two_s["witness_ids"].remove("non_outsidein_rx::item3:rx::cond2")
        two_s["limit_ids"] = ["non_outsidein_rx::item3:rx::cond2"]

        md = e2.render_readme(mod, provenance, controls)
        self.assertNotIn("has a checked finite-tree JCAQP certificate", md)
        self.assertIn(
            "`diverging_result::item1:diverge::def` hit the per-instance budget (`limit`)",
            md,
        )
        self.assertNotIn("five copies of `snd` plus `non_outsidein_rx::item3:rx::cond2`", md)
        self.assertIn("budget-stopped (`limit`): `non_outsidein_rx::item3:rx::cond2`", md)


class QualificationAndTranslationTests(unittest.TestCase):
    def setUp(self) -> None:
        self.recs, self.by_id = _load_e1_records()

    def test_direct_positive_y_exact_bounds_and_root_swap_rejection(self) -> None:
        tr = e2.classify_and_translate(self.by_id["toplevel_pattern_hidden::item10:y::def"])
        self.assertTrue(tr["qualified"])
        self.assertEqual(tr["qualification"], "direct_strict")
        self.assertEqual((tr["n_vars"], tr["m_dag_nodes"], tr["r_max_arity"]), (2, 4, 2))
        bodies = e2.propose_unify_and_ground(tr)
        self.assertIsNotNone(bodies)
        nodes, roots = e2.intern_strategy_dag(bodies)
        val = e2.validate_witness_original(tr, nodes, roots)
        self.assertTrue(val["ok"])
        self.assertEqual(val["k_strategy_nodes"], 2)
        self.assertEqual(val["certificate_bound_K"], 20908)

        # Negative control: swap roots -> must fail validation.
        swapped = [roots[1], roots[0]]
        bad = e2.validate_witness_original(tr, nodes, swapped)
        self.assertFalse(bad["ok"])

    def test_residual_grounding_of_array_and_corruption_rejection(self) -> None:
        tr = e2.classify_and_translate(self.by_id["compact_array::item11:of_array::def"])
        self.assertTrue(tr["qualified"])
        self.assertEqual(tr["qualification"], "anchor_stripped")
        bodies = e2.propose_unify_and_ground(tr)
        self.assertIsNotNone(bodies)
        nodes, roots = e2.intern_strategy_dag(bodies)
        val = e2.validate_witness_original(tr, nodes, roots)
        self.assertTrue(val["ok"])

        # Corrupt free element coordinate (solver var 3) to a distinct constant.
        corrupt = list(bodies)
        corrupt[3] = ("app", 2, ())
        cnodes, croots = e2.intern_strategy_dag(corrupt)
        self.assertFalse(e2.validate_witness_original(tr, cnodes, croots)["ok"])

    def test_non_identity_binder_permutation(self) -> None:
        rec = e2.make_permuted_binder_e1_record()
        tr = e2.classify_and_translate(rec)
        self.assertTrue(tr["qualified"])
        self.assertEqual(tr["qualification"], "anchor_stripped")
        self.assertEqual(tr["solver_to_local"], [1, 0, 2])
        self.assertEqual(tr["local_to_solver"], {1: 0, 0: 1, 2: 2})
        bodies = e2.propose_unify_and_ground(tr)
        self.assertIsNotNone(bodies)
        # Solver 0 (local 1) must be F(A, B), solver 1 (local 0) = A, solver 2 (local 2) = B.
        self.assertEqual(bodies[0], ("app", 2, (("app", 0, ()), ("app", 1, ()))))
        self.assertEqual(bodies[1], ("app", 0, ()))
        self.assertEqual(bodies[2], ("app", 1, ()))
        nodes, roots = e2.intern_strategy_dag(bodies)
        self.assertTrue(e2.validate_witness_original(tr, nodes, roots)["ok"])

    def test_two_row_data_shape_and_original_branch_corruption(self) -> None:
        tr = e2.classify_and_translate(self.by_id["non_outsidein_rx::item3:rx::cond2"])
        self.assertTrue(tr["qualified"])
        self.assertEqual(tr["qualification"], "two_row_data_shape")
        self.assertEqual(tr["e1_eligibility"], "requires_translation")
        self.assertTrue(tr["is_family"])
        self.assertEqual(len(tr["rows_exprs"]), 2)
        bodies = e2.propose_unify_and_ground(tr)
        self.assertIsNotNone(bodies)
        nodes, roots = e2.intern_strategy_dag(bodies)
        val = e2.validate_witness_original(tr, nodes, roots)
        self.assertTrue(val["ok"])
        self.assertNotIn("certificate_bound_K", val)

        # Corrupt t1 (anchor coordinate 0, used only in unconditional shape branch row 0)
        # while keeping conditional branch row 1 satisfied -> validator must reject!
        corrupt = list(bodies)
        corrupt[0] = ("app", tr["first_nullary_sid"], ())
        cnodes, croots = e2.intern_strategy_dag(corrupt)
        bad = e2.validate_witness_original(tr, cnodes, croots)
        self.assertFalse(bad["ok"])

    def test_full_signature_max_arity_preserved(self) -> None:
        tr = e2.classify_and_translate(self.by_id["unreachable_payload::item22:saved::def"])
        self.assertTrue(tr["qualified"])
        self.assertEqual(tr["r_max_arity"], 4)
        _, _, K = e2.certificate_bound(tr["n_vars"], tr["m_dag_nodes"], tr["r_max_arity"])
        self.assertEqual(K, 52779)

    def test_fail_closed_mutations_and_unsupported_inputs(self) -> None:
        base = self.by_id["compact_array::item10:of_bytes::def"]
        self.assertTrue(e2.classify_and_translate(base)["qualified"])

        # 1. Duplicate effective binder.
        m1 = copy.deepcopy(base)
        m1["instance_prefix_effective"][0]["vars"].append(0)
        self.assertFalse(e2.classify_and_translate(m1)["qualified"])

        # 2. Omitted effective binder.
        m2 = copy.deepcopy(base)
        m2["instance_prefix_effective"][0]["vars"] = [0, 1, 2]
        self.assertFalse(e2.classify_and_translate(m2)["qualified"])

        # 3. Altered anchor position: place anchor (orig_id=1) in a SECOND forall block
        # after an unused outer forall block (orig_id=999), and update projected raw and
        # effective prefixes consistently so ONLY the outermost-anchor guard fires.
        m3 = copy.deepcopy(base)
        m3["full_prefix_blocks"] = [
            {"quant": "forall", "vars": [999]},
            {"quant": "exists", "vars": [2, 3]},
            {"quant": "forall", "vars": [1]},
            {"quant": "exists", "vars": [5]},
        ]
        m3["instance_prefix_raw"] = [
            {"quant": "exists", "vars": [1, 2]},
            {"quant": "forall", "vars": [0]},
            {"quant": "exists", "vars": [3]},
        ]
        m3["instance_prefix_effective"] = [
            {"quant": "exists", "vars": [0, 1, 2, 3]},
        ]
        tr3 = e2.classify_and_translate(m3)
        self.assertFalse(tr3["qualified"])
        self.assertTrue(
            any("is not in outermost forall block" in e for e in tr3["structural_errors"]),
            f"expected outermost-anchor diagnostic, got: {tr3['structural_errors']}",
        )
        self.assertFalse(
            any("instance_prefix_raw mismatch" in e for e in tr3["structural_errors"]),
            f"raw prefix should stay consistent: {tr3['structural_errors']}",
        )

        # 4. Arity mismatch in term_graph.
        m4 = copy.deepcopy(base)
        for nd in m4["term_graph"]:
            if nd["k"] == "app" and nd["args"]:
                nd["args"].pop()
                break
        self.assertFalse(e2.classify_and_translate(m4)["qualified"])

        # 5. Missing nullary constant.
        m5 = copy.deepcopy(self.by_id["toplevel_pattern_hidden::item10:y::def"])
        for s in m5["signature"]:
            if s["arity"] == 0:
                s["arity"] = 1
        self.assertFalse(e2.classify_and_translate(m5)["qualified"])

        # 6. Cyclic DAG node.
        m6 = copy.deepcopy(base)
        m6["term_graph"][-1]["args"][0] = m6["term_graph"][-1]["id"]
        self.assertFalse(e2.classify_and_translate(m6)["qualified"])

        # 7. Written signature flag on anchor_stripped row.
        for flag in ("item_has_written", "item_has_rigid_written", "solver_has_written_arg"):
            m7 = copy.deepcopy(base)
            m7[flag] = True
            tr7 = e2.classify_and_translate(m7)
            self.assertFalse(tr7["qualified"])
            self.assertIn("written_signature_present", tr7["exclusion_reasons"])

        # 8. Non-data variable in unconditional shape branch (universal var in C0).
        rx = copy.deepcopy(self.by_id["non_outsidein_rx::item3:rx::cond2"])
        # Replace an endpoint of C0 with universal variable t6 (local 4).
        t6_node = next(
            nd["id"] for nd in rx["term_graph"] if nd["k"] == "var" and nd["var"] == 4
        )
        rx["unconditional_shape_branches"][0]["conclusion_equations"][0]["rhs"] = t6_node
        tr_rx = e2.classify_and_translate(rx)
        self.assertFalse(tr_rx["qualified"])
        self.assertIn("non_data_unconditional_shape_branch", tr_rx["exclusion_reasons"])

        # 9. Non-data output (existential after forall) in unconditional shape branch.
        rx2 = copy.deepcopy(self.by_id["non_outsidein_rx::item3:rx::cond2"])
        # Move local 3 (t5, used in C0) after forall t6 (local 4) in full/raw/eff prefixes.
        rx2["full_prefix_blocks"] = [
            {"quant": "forall", "vars": [rx2["vars"][0]["orig_id"]]},
            {"quant": "exists", "vars": [rx2["vars"][1]["orig_id"], rx2["vars"][2]["orig_id"]]},
            {"quant": "forall", "vars": [rx2["vars"][4]["orig_id"]]},
            {"quant": "exists", "vars": [rx2["vars"][3]["orig_id"]]},
        ]
        rx2["instance_prefix_raw"] = [
            {"quant": "forall", "vars": [0]},
            {"quant": "exists", "vars": [1, 2]},
            {"quant": "forall", "vars": [4]},
            {"quant": "exists", "vars": [3]},
        ]
        rx2["instance_prefix_effective"] = [
            {"quant": "exists", "vars": [0, 1, 2]},
            {"quant": "forall", "vars": [4]},
            {"quant": "exists", "vars": [3]},
        ]
        tr_rx2 = e2.classify_and_translate(rx2)
        self.assertFalse(tr_rx2["qualified"])
        self.assertIn("non_data_unconditional_shape_branch", tr_rx2["exclusion_reasons"])

        # 10. Real corpus exclusions.
        for rid, reason in [
            ("compare_term_indices::item9:distinct::cond3", "negative_cfalse_branch"),
            ("diverging_result::item0:loop::def", "recursive_or_so_pred_concl"),
            ("constructor_value_bounds::item7:checked::def", "alien_subterm"),
            ("impossible_maximum::item3:safe::comp2", "component_scope_not_standalone"),
        ]:
            tr_u = e2.classify_and_translate(self.by_id[rid])
            self.assertFalse(tr_u["qualified"])
            self.assertIn(reason, tr_u["exclusion_reasons"])

    def test_duplicate_e1_id_and_manifest_hash_mismatch_fail_closed(self) -> None:
        with tempfile.TemporaryDirectory(prefix="test_e2_fail_") as td:
            tmp = Path(td)
            e1_copy = tmp / "e1"
            shutil.copytree(e2.DEFAULT_E1_DIR, e1_copy, copy_function=shutil.copyfile)

            # Duplicate ID: also update programs.csv and summary.json counts so that
            # reconciliation cannot mask the duplicate-ID guard under test.
            jsonl = e1_copy / "e2_one_implication.jsonl"
            lines = jsonl.read_text(encoding="utf-8").splitlines()
            dup_rec = json.loads(lines[0])
            jsonl.write_text("\n".join(lines + [lines[0]]) + "\n", encoding="utf-8")

            csv_p = e1_copy / "programs.csv"
            csv_lines = csv_p.read_text(encoding="utf-8").splitlines()
            header = csv_lines[0].split(",")
            scope_col = {
                "definition": "e2_def_exports",
                "one_conditional_with_shape": "e2_cond_shape_exports",
                "component": "e2_comp_exports",
            }[dup_rec["scope"]]
            new_csv = [csv_lines[0]]
            for row_line in csv_lines[1:]:
                cols = row_line.split(",")
                if cols[0] == dup_rec["program"]:
                    idx_s = header.index(scope_col)
                    cols[idx_s] = str(int(cols[idx_s]) + 1)
                    if dup_rec["eligibility"] == "eligible_direct_strict":
                        idx_e = header.index("e2_eligible_strict")
                        cols[idx_e] = str(int(cols[idx_e]) + 1)
                    elif dup_rec["eligibility"] == "eligible_after_anchor_strip":
                        idx_e = header.index("e2_eligible_anchor_strip")
                        cols[idx_e] = str(int(cols[idx_e]) + 1)
                new_csv.append(",".join(cols))
            csv_p.write_text("\n".join(new_csv) + "\n", encoding="utf-8")

            sum_p = e1_copy / "summary.json"
            sum_obj = json.loads(sum_p.read_text(encoding="utf-8"))
            sum_obj["e2_export"]["total_records"] += 1
            sum_obj["e2_export"]["by_scope"][dup_rec["scope"]] += 1
            sum_obj["e2_export"]["by_eligibility"][dup_rec["eligibility"]] += 1
            sum_p.write_text(json.dumps(sum_obj), encoding="utf-8")

            with self.assertRaisesRegex(ValueError, "duplicate E1 id"):
                e2.load_and_reconcile_e1(
                    e1_dir=e1_copy, expected_jsonl_sha256=None
                )

            # Tampered manifest hash must trigger the manifest SHA-256 guard.
            shutil.rmtree(e1_copy)
            shutil.copytree(e2.DEFAULT_E1_DIR, e1_copy, copy_function=shutil.copyfile)
            prov_p = e1_copy / "provenance.json"
            prov = json.loads(prov_p.read_text(encoding="utf-8"))
            prov["manifest_sha256"] = "0" * 64
            prov_p.write_text(json.dumps(prov), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "manifest SHA-256 mismatch"):
                e2.load_and_reconcile_e1(e1_dir=e1_copy)


class ValidatorAndParserNegativeControls(unittest.TestCase):
    def test_scope_consistency_entailment_and_borrow_rejections(self) -> None:
        a_c = ("app", 0, ())
        f_app = lambda x, y: ("app", 1, (x, y))

        # Late universal reference in Demo.early -> scope error.
        early_tr = e2.make_synthetic_translated(
            cid="early",
            arities=[0, 2],
            universal=[True, False, True],
            rows_exprs=[([(("var", 0), f_app(("var", 2), a_c))], [(("var", 1), ("var", 2))])],
        )
        nodes, roots = e2.intern_strategy_dag([("var", 0), ("var", 2), ("var", 2)])
        self.assertFalse(e2.validate_witness_original(early_tr, nodes, roots)["ok"])

        # Universal mapped to constant -> scope error.
        nodes_u, roots_u = e2.intern_strategy_dag([a_c, a_c, ("var", 2)])
        self.assertFalse(e2.validate_witness_original(early_tr, nodes_u, roots_u)["ok"])

        # Consistency failure (clashing premise D[B]).
        clash_tr = e2.make_synthetic_translated(
            cid="clash",
            arities=[0, 2],
            universal=[True, False],
            rows_exprs=[([(("var", 1), f_app(a_c, a_c))], [(("var", 0), a_c)])],
        )
        cn, cr = e2.intern_strategy_dag([("var", 0), a_c])
        self.assertFalse(e2.validate_witness_original(clash_tr, cn, cr)["ok"])

        # Entailment failure (empty premise, conclusion unifiable but not entailed).
        exp_tr = e2.make_synthetic_translated(
            cid="expose",
            arities=[0, 2],
            universal=[False, True],
            rows_exprs=[([], [(("var", 0), ("var", 1))])],
        )
        en, er = e2.intern_strategy_dag([a_c, ("var", 1)])
        self.assertFalse(e2.validate_witness_original(exp_tr, en, er)["ok"])

        # Two-row borrow control: fails separate-row check.
        borrow_tr = e2.make_synthetic_translated(
            cid="borrow",
            arities=[0, 2],
            universal=[True],
            rows_exprs=[([(("var", 0), a_c)], []), ([], [(("var", 0), a_c)])],
            is_family=True,
        )
        bn, br = e2.intern_strategy_dag([("var", 0)])
        self.assertFalse(e2.validate_witness_original(borrow_tr, bn, br)["ok"])

    def test_parse_lean_solve_repr_and_decode(self) -> None:
        self.assertEqual(
            e2.parse_lean_solve_repr("JCA.Decision.Syntax.Result.no"),
            ("negative", None),
        )
        self.assertEqual(
            e2.parse_lean_solve_repr("JCA.Decision.Syntax.Result.invalid"),
            ("invalid", None),
        )
        kind, eqs = e2.parse_lean_solve_repr(
            "JCA.Decision.Syntax.Result.answer [(JCA.Decision.Syntax.Expr.var 1, "
            "JCA.Decision.Syntax.Expr.app 1 [JCA.Decision.Syntax.Expr.var 0, "
            "JCA.Decision.Syntax.Expr.var 0])]"
        )
        self.assertEqual(kind, "answer")
        bodies = e2.decode_lean_answer_to_bodies([True, False], eqs)
        self.assertEqual(bodies, [("var", 0), ("app", 1, (("var", 0), ("var", 0)))])

    def test_subprocess_timeout_returns_limit_never_negative(self) -> None:
        # Exercise the exact Popen/process-group timeout path cleanly without requiring Lean.
        orig_popen = subprocess.Popen

        def fake_popen(cmd, **kwargs):
            return orig_popen([sys.executable, "-c", "import time; time.sleep(10)"], **kwargs)

        subprocess.Popen = fake_popen  # type: ignore[assignment]
        try:
            res = e2.run_lean_script("#eval 0", lean_dir=BENCH_DIR, timeout_s=0.1)
        finally:
            subprocess.Popen = orig_popen  # type: ignore[assignment]
        self.assertEqual(res["status"], "limit")
        self.assertEqual(res["stage"], "lean_stdin")


class StubVerificationTests(unittest.TestCase):
    def test_stub_verifier_negative_controls(self) -> None:
        _, by_id = _load_e1_records()
        rec = by_id["compact_array::item10:of_bytes::def"]
        rec["e2_schema_version"] = 2
        rec["omitted_stubs"] = [{
            "branch_index": 0, "pred_u_id": 1, "arg_kind": "var", "var_id": 0,
            "quant": "exists", "fresh_outside_stubs": True,
        }]
        self.assertTrue(e2.classify_and_translate(rec)["qualified"])
        for key, bad, error in [
            ("pred_u_id", 999, "pred_u id"),
            ("pred_u_id", True, "pred_u id"),
            ("arg_kind", "cons", "non-variable"),
            ("quant", "forall", "inconsistent binder"),
            ("var_id", 999, "inconsistent binder"),
            ("var_id", 2, "inconsistent freshness"),
            ("fresh_outside_stubs", False, "inconsistent freshness"),
            ("fresh_outside_stubs", 1, "freshness flag"),
            ("branch_index", 1, "branch index"),
        ]:
            with self.subTest(field=key, value=bad):
                changed = copy.deepcopy(rec)
                changed["omitted_stubs"][0][key] = bad
                with self.assertRaisesRegex(ValueError, error):
                    e2.classify_and_translate(changed)

        for changes, error in [
            (dict(arg_kind="cons", var_id=None, quant=None, fresh_outside_stubs=None), "non-variable"),
            (dict(var_id=2, fresh_outside_stubs=False), "not fresh"),
        ]:
            changed = copy.deepcopy(rec)
            changed["omitted_stubs"][0].update(changes)
            with self.assertRaisesRegex(ValueError, error):
                e2.classify_and_translate(changed)
        universal = copy.deepcopy(rec)
        universal["full_prefix_blocks"][0]["quant"] = "forall"
        universal["omitted_stubs"][0]["quant"] = "forall"
        with self.assertRaisesRegex(ValueError, "expected an existential"):
            e2.classify_and_translate(universal)

        del rec["omitted_stubs"]
        with self.assertRaisesRegex(ValueError, "missing omitted_stubs"):
            e2.classify_and_translate(rec)
        rec["omitted_stubs"] = []
        with self.assertRaisesRegex(ValueError, "stub count mismatch"):
            e2.classify_and_translate(rec)
        rec["parent_branch_counts"]["stubs"] = 0
        with self.assertRaisesRegex(ValueError, "stub count mismatch with non-empty"):
            e2.classify_and_translate(rec)
        rec["parent_branch_counts"]["non_empty_concl"] = 1
        with self.assertRaisesRegex(ValueError, "anchor and omitted stubs disagree"):
            e2.classify_and_translate(rec)

    def _schema_2_replay(self):
        """Return schema 2 records, their index and a replay over a scratch copy of E1."""
        # In this corpus each omitted branch fills the sole gap in the branch
        # indices and binds original variable 0. Recreate those rows without OCaml.
        records, by_id = _load_e1_records()
        for rec in records:
            rec["e2_schema_version"] = 2
            rec["omitted_stubs"] = []
            if rec["parent_branch_counts"]["stubs"]:
                indices = set(range(rec["parent_branch_counts"]["total"]))
                for key in ("parent_branch_indices", "unconditional_shape_branch_indices",
                            "negative_branch_indices", "empty_conclusion_branch_indices"):
                    indices.difference_update(rec[key])
                idx, = indices
                pid, = (a["id"] for a in rec["non_equation_atoms"]["prem"] if a["k"] == "pred_u")
                rec["omitted_stubs"].append({
                    "branch_index": idx, "pred_u_id": pid, "arg_kind": "var", "var_id": 0,
                    "quant": "exists", "fresh_outside_stubs": True,
                })

        td = tempfile.TemporaryDirectory(prefix="test_e2_stubs_")
        self.addCleanup(td.cleanup)
        inputs = Path(td.name) / "e1"
        shutil.copytree(e2.DEFAULT_E1_DIR, inputs, copy_function=shutil.copyfile)

        def replay(verify=False, pins=e2.PINNED_E1_EXPORTS):
            (inputs / "e2_one_implication.jsonl").write_text(
                "".join(json.dumps(r, sort_keys=True) + "\n" for r in records), encoding="utf-8"
            )
            return e2.replay_saved_results(
                e1_dir=inputs, expected_jsonl_sha256=pins, verify_stubs=verify,
                probe_bin=inputs / "absent", use_lean=False,
            )

        return records, by_id, replay

    def test_schema_2_replays_offline(self) -> None:
        _, _, replay = self._schema_2_replay()
        for verify in (False, True):
            with self.subTest(verify_stubs=verify):
                res = replay(verify)
                self.assertTrue(res["stubs_verified"])
                self.assertEqual(res["stub_source"], "omitted_stubs")
                self.assertEqual(res["stubs_checked"], 17)
                self.assertEqual(res["witnesses_replayed"], 18)

    def test_schema_2_excluded_component_needs_no_parent_predicate(self) -> None:
        _, by_id, replay = self._schema_2_replay()
        comp = by_id["impossible_maximum::item3:safe::comp2"]
        counts = comp["parent_branch_counts"]
        comp["omitted_stubs"].append({
            "branch_index": counts["total"], "pred_u_id": 99, "arg_kind": "var",
            "var_id": 999, "quant": "exists", "fresh_outside_stubs": True,
        })
        comp["full_prefix_blocks"][0]["vars"].append(999)
        for key in ("total", "non_empty_concl", "stubs"):
            counts[key] += 1
        self.assertEqual(replay(pins=None)["witnesses_replayed"], 18)

    def test_schema_2_rejects_wrong_predicate_and_downgrade(self) -> None:
        _, by_id, replay = self._schema_2_replay()
        rx = by_id["non_outsidein_rx::item3:rx::cond2"]
        rx["omitted_stubs"][0]["pred_u_id"] = 999
        with self.assertRaisesRegex(ValueError, "E1 JSONL SHA-256 mismatch"):
            replay()
        with self.assertRaisesRegex(ValueError, "pred_u id"):
            replay(pins=None)
        rx["e2_schema_version"] = 1
        del rx["omitted_stubs"]
        with self.assertRaisesRegex(ValueError, "requires the exact E1 pin"):
            replay(pins=None)

    def test_live_shape_probe_verifies_all_17_omitted_stubs(self) -> None:
        if not PROBE_BIN.is_file():
            self.skipTest(f"ShapeProbe binary not found at {PROBE_BIN}")
        e1 = e2.load_and_reconcile_e1(verify_pin=False)
        anchored = [
            rec
            for rec in e1["records"]
            if (tr := e2.classify_and_translate(rec))["qualified"]
            and tr["anchor_pred_u_id"] is not None
        ]
        self.assertEqual(len(anchored), 17)
        res = e2.probe_and_verify_stubs(
            target_records=anchored,
            manifest_by_program=e1["manifest_by_program"],
            probe_bin=PROBE_BIN,
            corpus_rev=e1["e1_provenance"]["corpus_rev"],
        )
        self.assertEqual(len(res), 17)
        for rid, info in res.items():
            self.assertTrue(info["ok"], f"stub verification failed for {rid}: {info}")
            self.assertTrue(info["regenerated_record_exact_match"])


def _regen_segments(command: str) -> list[list[str]]:
    """Split a recorded command into its `&&`-joined steps, honouring shell quoting."""
    lexer = shlex.shlex(command, posix=True, punctuation_chars=True)
    lexer.whitespace_split = True
    segments: list[list[str]] = [[]]
    depth = 0
    for tok in lexer:
        if tok == "&&" and depth == 0:
            segments.append([])
            continue
        depth += {"(": 1, ")": -1}.get(tok, 0)
        segments[-1].append(tok)
    return segments


class RegenerationCommandTests(unittest.TestCase):
    """The recorded command replays the inputs the run read (#954), as E1's does (#923)."""

    def _override_args(self, root: Path, *extra: str):
        return e2.build_arg_parser().parse_args([
            "--e1-dir", str(root / "e1 export"),
            "--out-dir", str(root / "e2 results"),
            "--manifest", str(root / "user manifest.tsv"),
            "--examples-dir", str(root / "fixture dir"),
            "--lean-dir", str(root / "lean project"),
            "--probe-bin", str(root / "old probe"),
            "--verify-pin", "--verify-stubs",
            "--instance-timeout", "12", "--budget-control-timeout", "2.5",
            *extra,
        ])

    def test_regeneration_preserves_overrides(self) -> None:
        with tempfile.TemporaryDirectory(prefix="E2 user's inputs ") as td:
            root = Path(td).resolve()
            args = self._override_args(root, "--lean-replay")
            steps = _regen_segments(e2._build_regen_command(args, "ShapeProbe.exe"))
            # Lean builds where the replay reads it.
            self.assertEqual(steps[:-1], [["(", "cd", str(root / "lean project"),
                                           "&&", "lake", "build", ")"]])
            self.assertEqual(steps[-1][:2], ["python3", "bench/certificate_search.py"])
            self.assertEqual(e2.build_arg_parser().parse_args(steps[-1][2:]), args)

    def test_regeneration_records_every_flag(self) -> None:
        def command(args) -> str:
            # As for the legacy E1 pin, the one export whose stub check runs the probe.
            return e2._build_regen_command(
                args, "ShapeProbe.exe" if args.verify_stubs else "unchecked"
            )

        recorded_flags.check_flags_recorded(
            self, e2.build_arg_parser(), command, "bench/certificate_search.py",
            read_only_with={
                "--lean-dir": ["--lean-replay"],
                "--probe-bin": ["--verify-stubs"],
                "--instance-timeout": ["--lean-replay"],
                "--budget-control-timeout": ["--lean-replay"],
            },
            not_replayed={
                "--help",  # exits before a run
                "--replay-only",  # rechecks saved results and records no command
            },
        )

    def test_regeneration_records_exact_limits(self) -> None:
        parser = e2.build_arg_parser()
        for flag in ("--instance-timeout", "--budget-control-timeout"):
            for value in ("0.00009999999", "2", "1e16"):
                with self.subTest(flag=flag, value=value):
                    args = parser.parse_args(["--lean-replay", flag, value])
                    steps = _regen_segments(e2._build_regen_command(args, "unchecked"))
                    self.assertEqual(parser.parse_args(steps[-1][2:]), args)

    def test_limits_must_be_positive_and_finite(self) -> None:
        parser = e2.build_arg_parser()
        for flag in ("--instance-timeout", "--budget-control-timeout"):
            for value in ("-1", "0", "-0.0", "nan", "inf", "-inf", "1e999", "soon"):
                with self.subTest(flag=flag, value=value):
                    stderr = io.StringIO()
                    with redirect_stderr(stderr), self.assertRaises(SystemExit) as refused:
                        parser.parse_args([f"{flag}={value}"])
                    self.assertEqual(refused.exception.code, 2)
                    self.assertIn(
                        f"argument {flag}: not a positive finite number of seconds: {value!r}",
                        stderr.getvalue(),
                    )

    def test_explicit_default_probe_is_recorded(self) -> None:
        probe = str(cs.DEFAULT_PROBE_BIN.resolve())
        args = e2.build_arg_parser().parse_args(["--verify-stubs", "--probe-bin", probe])
        steps = _regen_segments(e2._build_regen_command(args, "ShapeProbe.exe"))
        self.assertEqual(len(steps), 1)
        self.assertEqual(e2.build_arg_parser().parse_args(steps[0][2:]), args)

    def test_recorded_probe_is_the_probe_run(self) -> None:
        parser = e2.build_arg_parser()
        omitted = parser.parse_args(["--verify-stubs"])
        self.assertIsNone(e2.resolve_probe_bin(omitted))
        self.assertNotIn("--probe-bin", e2._build_regen_command(omitted, "ShapeProbe.exe"))
        # An unset shell variable gives an empty value: never the built probe.
        empty = parser.parse_args(["--verify-stubs", "--probe-bin", ""])
        run_probe = e2.resolve_probe_bin(empty)
        self.assertIsNotNone(run_probe)
        self.assertFalse(run_probe.is_file())
        with self.assertRaises(FileNotFoundError):
            e2.probe_and_verify_stubs(
                target_records=[], manifest_by_program={}, probe_bin=run_probe,
                corpus_rev="0" * 40,
            )
        steps = _regen_segments(e2._build_regen_command(empty, "ShapeProbe.exe"))
        recorded = parser.parse_args(steps[-1][2:])
        self.assertEqual(Path(recorded.probe_bin), run_probe)

    def test_regeneration_records_only_inputs_read(self) -> None:
        with tempfile.TemporaryDirectory(prefix="E2 user's inputs ") as td:
            root = Path(td).resolve()
            args = self._override_args(root)
            steps = _regen_segments(e2._build_regen_command(args, "omitted_stubs"))
            self.assertEqual(len(steps), 1)
            replayed = e2.build_arg_parser().parse_args(steps[0][2:])
            self.assertEqual(replayed.lean_dir, str(e2.DEFAULT_LEAN_DIR))
            self.assertIsNone(replayed.probe_bin)
            for field in ("e1_dir", "out_dir", "manifest", "examples_dir"):
                self.assertEqual(getattr(replayed, field), getattr(args, field))

    def test_default_inputs_reproduce_committed_command(self) -> None:
        args = e2.build_arg_parser().parse_args(
            ["--verify-pin", "--verify-stubs", "--lean-replay"]
        )
        prov = json.loads(
            (e2.DEFAULT_OUT_DIR / "provenance.json").read_text(encoding="utf-8")
        )
        # The committed run probed the legacy E1 pin's stubs with the default probe.
        command = e2._build_regen_command(args, "ShapeProbe.exe")
        self.assertNotIn("dune", command)
        # The archived run came from a script that left the build to the reader. A run
        # of the present script records no such step, and its results must pass too.
        self.assertEqual(
            prov["regeneration_command"].removeprefix("dune build src/ShapeProbe.exe && "),
            command,
        )


class LiveControlsTests(unittest.TestCase):
    def test_replay_is_refused_without_the_lean_project(self) -> None:
        with (tempfile.TemporaryDirectory() as td,
              mock.patch.object(e2, "DEFAULT_LEAN_DIR", Path(td) / "lean")):
            with mock.patch(f"{__name__}.RUN_LEAN_REPLAY", False):
                setUpModule()
            with (mock.patch(f"{__name__}.RUN_LEAN_REPLAY", True),
                  self.assertRaisesRegex(RuntimeError, "from the source tree")):
                setUpModule()

    def test_controls_suite(self) -> None:
        _, by_id = _load_e1_records()
        ctrls = e2.run_controls(
            e1_records_by_id=by_id,
            use_lean=RUN_LEAN_REPLAY,
            budget_timeout_s=1.0,
        )
        if RUN_LEAN_REPLAY:
            for c in ctrls:
                self.assertEqual(c["status"], "passed", f"control failed: {c}")
                self.assertTrue(c["passed"], f"control failed: {c}")
        else:
            # Without Lean, Lean-dependent controls must be explicitly marked skipped
            # (never reported as passed), while pure-Python controls must pass.
            skipped = [c for c in ctrls if c["status"] == "skipped"]
            executed = [c for c in ctrls if c["status"] != "skipped"]
            self.assertGreater(len(skipped), 0)
            self.assertGreater(len(executed), 0)
            for c in skipped:
                self.assertIsNone(c["passed"])
            for c in executed:
                self.assertEqual(c["status"], "passed", f"control failed: {c}")
                self.assertTrue(c["passed"], f"control failed: {c}")


class CommandLineTests(unittest.TestCase):
    PROBE_TEST = "StubVerificationTests.test_live_shape_probe_verifies_all_17_omitted_stubs"
    OTHER_TEST = "RegenerationCommandTests.test_limits_must_be_positive_and_finite"

    def test_a_test_name_is_not_taken_for_the_probe(self) -> None:
        # The second name keeps a suite that swallows the first from running this test again.
        proc = run_suite(__file__, "CommandLineTests.nope", self.OTHER_TEST)
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("has no attribute 'nope'", proc.stderr)

    def test_named_test_runs_a_probe_without_an_exe_suffix(self) -> None:
        if not PROBE_BIN.is_file():
            self.skipTest(f"ShapeProbe binary not found at {PROBE_BIN}")
        with tempfile.TemporaryDirectory(prefix="it's ") as directory:
            probe = Path(directory, "probe")
            ran = write_wrapper(probe, PROBE_BIN.absolute())
            proc = run_suite(__file__, "--probe-bin", str(probe), self.PROBE_TEST)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertIn("Ran 1 test ", proc.stderr)
            self.assertTrue(ran.exists(), "the suite ran another probe")

    def test_missing_probe_is_refused_before_any_test(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            missing = Path(directory, "probe")
            proc = run_suite(__file__, f"--probe-bin={missing}", self.OTHER_TEST)
        self.assertEqual(proc.returncode, 2, proc.stderr)
        self.assertIn(f"--probe-bin: not an executable file: {missing}", proc.stderr)
        self.assertNotIn("Ran ", proc.stderr)


if __name__ == "__main__":
    (probe_bin,), unittest_argv = take_binaries(sys.argv, "--probe-bin")
    PROBE_BIN = probe_bin or PROBE_BIN
    unittest.main(argv=unittest_argv, verbosity=2)

#!/usr/bin/env python3
"""Controls for the search-fault catalogue, FaultProbe, and study runner."""

import csv
import io
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import search_faults as sf


ROOT = Path(sf.ROOT)


class CatalogueAndPurity(unittest.TestCase):
    def test_manifest_and_patches_valid(self):
        digest, entries = sf.load_manifest()
        self.assertEqual(len(digest), 64)
        self.assertEqual(len(entries), 12)
        for entry in entries:
            with self.subTest(fault=entry["fault"]):
                proc = subprocess.run(
                    ["patch", "--dry-run", "-p1", "--batch", "--forward"],
                    input=entry["patch_path"].read_bytes(),
                    cwd=ROOT, capture_output=True,
                )
                self.assertEqual(
                    proc.returncode, 0,
                    proc.stdout.decode("utf-8", "replace") + proc.stderr.decode("utf-8", "replace"),
                )

    def test_patch_purity_rejects_checker_and_outside_src(self):
        for bad, msg in [
            ("--- a/src/Checker.ml\n+++ b/src/Checker.ml\n", "forbidden checker file"),
            ("--- a/src/Smt.ml\n+++ b/src/Smt.ml\n", "forbidden checker file"),
            ("--- a/src/SmtDecls.ml\n+++ b/src/SmtDecls.ml\n", "forbidden checker file"),
            ("--- a/bench/evaluate.py\n+++ b/bench/evaluate.py\n", "outside src/"),
            ("", "modifies no files"),
        ]:
            with self.subTest(msg=msg), self.assertRaisesRegex(ValueError, msg):
                sf.parse_patch_targets(bad, "synthetic")

    def test_manifest_rejects_tampered_sha(self):
        with tempfile.TemporaryDirectory() as td:
            td = Path(td)
            p = td / "01_fake.patch"
            p.write_text("--- a/src/NumQuery.ml\n+++ b/src/NumQuery.ml\n", encoding="utf-8")
            m = td / "manifest.tsv"
            m.write_text(
                "fault\tcategory\tfile\tpatch_sha256\tsummary\n"
                f"01_fake\treview41\tsrc/NumQuery.ml\t{'0' * 64}\tdesc\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                sf.load_manifest(m, td)

    def test_select_ablation_other_type_preserves_five_cells(self):
        digest, cells = sf.select_ablation_other_type()
        self.assertEqual(len(digest), 64)
        self.assertEqual(
            [(p, t, s, f) for p, t, s, f, _, _ in cells],
            [
                ("affine_quarters", "sprint", "branch_packages", ""),
                ("liquid_bsearch2_simpler", "dsolve", "hidden_witness_bounds", ""),
                ("liquid_bsearch2_simpler", "dsolve", "all", ""),
                ("translated_coordinate", "sprint", "affine_retry", ""),
                ("weighted_prefix_cycle", "sprint", "alias_reuse", "-full_annot"),
            ],
        )

    def test_write_output_refuses_existing_and_symlink(self):
        with tempfile.TemporaryDirectory() as td:
            td = Path(td)
            target = td / "out.csv"
            sf.write_output("ok\n", target)
            self.assertEqual(target.read_text(encoding="utf-8"), "ok\n")
            with self.assertRaisesRegex(ValueError, "already exists"):
                sf.write_output("overwrite\n", target)
            link = td / "dangling.csv"
            link.symlink_to(td / "missing.csv")
            with self.assertRaisesRegex(ValueError, "already exists"):
                sf.write_output("link\n", link)


class DiffClassification(unittest.TestCase):
    def test_diff_kinds(self):
        self.assertEqual(
            sf.classify_diff("accepted", "s1", "m1", "accepted", "s1", "m1"),
            ("unchanged", "no"),
        )
        self.assertEqual(
            sf.classify_diff("accepted", "s1", "m1", "accepted", "s2", "m1"),
            ("sig_changed", "yes"),
        )
        # Same interface, different exported OCaml (e.g., erased arm).
        self.assertEqual(
            sf.classify_diff("accepted", "s1", "m1", "accepted", "s1", "m2"),
            ("ml_only", "yes"),
        )
        self.assertEqual(
            sf.classify_diff("search_failure", "", "", "accepted", "s2", "m2"),
            ("new_accept", "yes"),
        )
        self.assertEqual(
            sf.classify_diff("accepted", "s1", "m1", "search_failure", "", ""),
            ("lost", "no"),
        )
        self.assertEqual(
            sf.classify_diff("search_failure", "", "", "search_failure", "", ""),
            ("unchanged", "no"),
        )
        self.assertEqual(
            sf.classify_diff("search_failure", "", "", "timeout", "", ""),
            ("both_failed", "no"),
        )


@unittest.skipUnless(shutil.which("timeout"), "probe controls need GNU timeout")
class ProbeExecution(unittest.TestCase):
    def test_probe_accepted_and_repeatable(self):
        src = b"let rec f x = x\ntest (f True)\n"
        r1 = sf.run_probe_on_source(sf.PROBE_EXE, src, [], export_if_accepted=True)
        r2 = sf.run_probe_on_source(sf.PROBE_EXE, src, [], export_if_accepted=True)
        self.assertEqual(r1["off_verdict"], "accepted")
        self.assertEqual(r1["on_verdict"], "accepted")
        self.assertEqual((r1["compile"], r1["link"], r1["runtime"]), ("ok", "ok", "ok"))
        self.assertEqual(r1["off_sig_sha256"], r2["off_sig_sha256"])
        self.assertEqual(r1["off_ml_sha256"], r2["off_ml_sha256"])

    def test_probe_keeps_assert_false_executable_post_inference(self):
        # Unguarded assert false arm is retained after inference without
        # passing -keep_assert_false during inference.
        src = (
            "datatype Tag : int\n"
            "datacons A : Tag 0\n"
            "datacons B : Tag 1\n"
            'external let bad : Tag 1 = "A"\n'
            "let rec f : Tag 1 → Bool = function A -> assert false | _ -> True\n"
            "test (f bad)\n"
        ).encode("utf-8")
        res = sf.run_probe_on_source(sf.PROBE_EXE, src, [], export_if_accepted=True)
        self.assertEqual(res["on_verdict"], "accepted")
        self.assertEqual((res["compile"], res["link"], res["runtime"]), ("ok", "ok", "assertion"))

    def test_probe_direct_refusal_records_unchecked_proposal(self):
        src, _ = sf.ev.read_fixture("liquid_bsearch2_harder4_exact")
        res = sf.run_probe_on_source(sf.PROBE_EXE, src, [])
        self.assertEqual(res["off_verdict"], "accepted")
        self.assertTrue(len(res["off_sig_sha256"]) == 64)
        self.assertTrue(len(res["off_ml_sha256"]) == 64)
        self.assertEqual(res["on_verdict"], "refuted")
        self.assertEqual((res["compile"], res["link"], res["runtime"]), ("", "", ""))

    def test_probe_search_failure_has_blank_checker_verdict(self):
        res = sf.run_probe_on_source(sf.PROBE_EXE, b"let bad = (1 + True)\n", [])
        self.assertEqual(res["off_verdict"], "search_failure")
        self.assertEqual(res["on_verdict"], "")
        self.assertEqual(res["off_sig_sha256"], "")

    def test_cli_checked_distinguishes_same_vs_other_signature(self):
        src = b"let x = 1\n"
        res = sf.run_probe_on_source(sf.PROBE_EXE, src, [])
        self.assertEqual(
            sf.run_cli_checked(sf.MAIN_EXE, src, [], res["off_sig_sha256"]),
            "accepted_same",
        )
        self.assertEqual(
            sf.run_cli_checked(sf.MAIN_EXE, src, [], "0" * 64),
            "accepted_other",
        )


if __name__ == "__main__":
    if len(sys.argv) > 2 and sys.argv[1].endswith(".exe") and sys.argv[2].endswith(".exe"):
        sf.PROBE_EXE = Path(sys.argv.pop(1)).resolve()
        sf.MAIN_EXE = Path(sys.argv.pop(1)).resolve()
    unittest.main()

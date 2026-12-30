#!/usr/bin/env python3
"""Controls for the search-fault catalogue, FaultProbe, and study runner.

Usage: python3 -B bench/test_search_faults.py [--probe-bin PATH] [--main-bin PATH] [unittest
arguments...]. The options name the FaultProbe and Main executables.
"""

import csv
import io
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import search_faults as sf
from suite_options import run_suite, take_binaries, write_wrapper


def measured_revision_or_skip(test):
    """The measured revision, skipping where the checkout lacks it.

    A source archive or a shallow clone cannot read the revision. CI fetches
    full history, so there a missing revision fails instead of skipping."""
    rev = sf.measured_revision()
    if not sf.revision_available(rev):
        if os.environ.get("GITHUB_ACTIONS") == "true":
            test.fail(f"measured revision {rev} is missing; CI's checkout must fetch it")
        test.skipTest(f"measured revision {rev} is not in this checkout")
    return rev


class CatalogueAndPurity(unittest.TestCase):
    def test_manifest_and_patches_valid(self):
        digest, entries = sf.load_manifest()
        self.assertEqual(len(digest), 64)
        self.assertEqual(len(entries), 12)
        self.assert_applicable(entries, sf.ROOT)

    def assert_applicable(self, entries, tree):
        for entry in entries:
            with self.subTest(fault=entry["fault"]):
                status, out = sf.dry_run_patch(entry["patch_path"].read_bytes(), tree)
                self.assertEqual(status, 0, f"port {entry['patch_path'].name} to the current "
                                 f"source and update its patch_sha256 in manifest.tsv:\n{out}")

    def test_published_study_replays_at_its_revision(self):
        # The catalogue follows the current sources, and may have left the
        # patches behind the published counts to that study's own revision.
        rev = measured_revision_or_skip(self)
        with tempfile.TemporaryDirectory() as td:
            sf.extract_revision(rev, td, ["src", "bench/search_faults"])
            measured = Path(td) / "bench/search_faults"
            digest, entries = sf.load_manifest(measured / "manifest.tsv", measured)
            self.assertEqual(digest, sf.bytes_digest((sf.RESULTS_DIR / "manifest.tsv").read_bytes()))
            self.assert_applicable(entries, td)

    def test_patch_check_fails_on_a_patch_the_sources_reject(self):
        _, entries = sf.load_manifest()
        entry = next(e for e in entries if e["fault"] == "03_dropped_branch")
        lines = entry["patch_path"].read_text(encoding="utf-8").splitlines(keepends=True)
        # A removed line, unlike an edge context line, gets no fuzz.
        first_removed = next(i for i, l in enumerate(lines)
                             if l.startswith("-") and not l.startswith("---"))
        lines[first_removed] = "-  (* absent from the sources *)\n"
        status, out = sf.dry_run_patch("".join(lines).encode("utf-8"), sf.ROOT)
        self.assertNotEqual(status, 0, out)
        self.assertIn("failed", out.lower())

    def test_check_patches_names_the_patch_that_does_not_apply(self):
        rev = measured_revision_or_skip(self)
        with patch.object(sf, "dry_run_patch", side_effect=[(0, ""), (1, "")] + [(0, "")] * 10):
            with self.assertRaisesRegex(ValueError, f"do not apply at {rev}: 02_dropped_residue$"):
                sf.check_patches(rev)

    def test_selection_restricts_the_baseline_and_the_faults(self):
        programs = [("p", "sprint", "", "", ""), ("q", "sprint", "", "", "")]
        probe = {"off_verdict": "search_failure", "off_sig_sha256": "", "off_ml_sha256": "",
                 "on_verdict": "", "compile": "", "link": "", "runtime": "", "detail": ""}
        rev = "a" * 40
        with (
            tempfile.TemporaryDirectory() as td,
            patch.object(sf.ev, "load_programs", return_value=programs),
            patch.object(sf.ev, "snapshot_fixtures", side_effect=lambda rows: (
                {r[0]: b"" for r in rows}, {r[0]: "1" * 64 for r in rows})),
            patch.object(sf, "run_probe_on_source", return_value=probe),
            patch.object(sf, "build_patched_binaries", return_value=("probe", "main", "0", "0")),
        ):
            base = Path(td) / "baseline.csv"
            exe = Path(td) / "compiler"
            exe.write_bytes(b"")
            base.write_text(sf.run_baseline(exe, exe, revision=rev, selection=("q",)),
                            encoding="utf-8")
            self.assertEqual(set(sf.load_baseline(base)[2]), {"q"})
            text = sf.run_fault_batch(["01_tighten_no_norm_by_lcd"], base,
                                      revision=rev, selection=("q",))
            self.assertTrue(text.splitlines()[-1].startswith("01_tighten_no_norm_by_lcd,q,"))
            with self.assertRaisesRegex(ValueError, "differ from the selected manifest rows"):
                sf.run_fault_batch(["01_tighten_no_norm_by_lcd"], base, revision=rev)

    def test_auto_row_runs_the_winning_settings(self):
        # FaultProbe checks inside each attempt, so -auto would retry a refuted answer.
        settings = ["-iterations_timeout", "24"]
        digest = "1" * 64
        probe = {"off_verdict": "accepted", "off_sig_sha256": "2" * 64, "off_ml_sha256": "3" * 64,
                 "on_verdict": "accepted", "compile": "", "link": "", "runtime": "", "detail": ""}
        rev = "a" * 40
        with (
            tempfile.TemporaryDirectory() as td,
            patch.object(sf.ev, "load_programs", return_value=[["capped_pair", "sprint", "-auto", "", ""]]),
            patch.object(sf.ev, "read_fixture", return_value=(b"", digest)),
            patch.object(sf, "run_probe_on_source", return_value=probe) as run,
            patch.object(sf, "build_patched_binaries", return_value=("probe", "main", "0", "0")),
        ):
            base, exe, ablation = (Path(td) / name for name in ("baseline.csv", "exe", "ablation.csv"))
            exe.write_bytes(b"")
            base.write_text(sf.run_baseline(exe, exe, revision=rev), encoding="utf-8")
            sf.run_fault_batch(["01_tighten_no_norm_by_lcd"], base, revision=rev)
            self.assertEqual([call.args[2] for call in run.call_args_list], [settings] * 2)
            ablation.write_text(
                "program,tier,strategy,outcome,flags,fixture_sha256\n"
                f"capped_pair,sprint,all,other type,-iterations_timeout 24,{digest}\n",
                encoding="utf-8")
            (cell,) = sf.select_ablation_other_type(ablation)[1]
            self.assertEqual(cell[3].split(), settings)
            fault = sf.load_manifest()[1][0]["fault"]
            results = Path(td) / "results.csv"
            results.write_text(
                f"# invargent: {rev}\n# baseline_sha256: {sf.bytes_digest(base.read_bytes())}\n"
                f"# manifest_sha256: {sf.load_manifest()[0]}\n" + ",".join(sf.RESULT_FIELDS) + "\n"
                f"{fault},capped_pair,accepted,{'2' * 64},{'5' * 64},ml_changed,yes,accepted,"
                "accepted_same,failed,,,\n", encoding="utf-8")
            sf.retry_exports(results, base, revision=rev)
            self.assertEqual(run.call_args.args[2], [*settings, "-full_annot"])

    def test_patched_runs_record_the_patched_profile(self):
        rev, digest = "a" * 40, "1" * 64
        probe = {"off_verdict": "accepted", "off_sig_sha256": "2" * 64, "off_ml_sha256": "3" * 64,
                 "on_verdict": "accepted", "compile": "", "link": "", "runtime": "", "detail": ""}
        manifest_digest, entries = sf.load_manifest()
        fault = entries[0]["fault"]

        def profiles(text):
            return [line for line in text.splitlines() if line.startswith("# profile:")]

        with tempfile.TemporaryDirectory() as td:
            td = Path(td)
            for name in ("dev", "release"):
                (td / name).write_text(f"#!/bin/sh\necho {name}\n", encoding="utf-8")
                (td / name).chmod(0o755)
            base, results = td / "baseline.csv", td / "results.csv"
            with (
                patch.object(sf.ev, "load_programs", return_value=[["p", "sprint", "", "", ""]]),
                patch.object(sf.ev, "read_fixture", return_value=(b"", digest)),
                patch.object(sf, "run_probe_on_source", return_value=probe),
                patch.object(sf, "build_patched_binaries",
                             return_value=(td / "dev", td / "dev", "0", "0")),
            ):
                base.write_text(sf.run_baseline(td / "dev", td / "dev", revision=rev), encoding="utf-8")
                # The checkout's own probe is of another profile, or not built at all.
                for checkout in ("release", "absent"):
                    with self.subTest(checkout=checkout), \
                         patch.object(sf, "PROBE_EXE", td / checkout), \
                         patch.object(sf.ev, "EXE", str(td / checkout)):
                        self.assertEqual(profiles(sf.run_fault_batch([fault], base, revision=rev)),
                                         ["# profile: dev"])
                        for status, recorded in (("failed", ["# profile: dev"]), ("ok", [])):
                            results.write_text(
                                f"# invargent: {rev}\n"
                                f"# baseline_sha256: {sf.bytes_digest(base.read_bytes())}\n"
                                f"# manifest_sha256: {manifest_digest}\n"
                                + ",".join(sf.RESULT_FIELDS) + "\n"
                                f"{fault},p,accepted,{'2' * 64},{'5' * 64},ml_changed,yes,accepted,"
                                f"accepted_same,{status},,,\n", encoding="utf-8")
                            self.assertEqual(
                                profiles(sf.retry_exports(results, base, revision=rev)), recorded)

    def test_missing_measured_revision_skips_locally_and_fails_in_ci(self):
        # A SkipTest escaping here would report this test as skipped, not
        # failed, so each outcome is caught and compared.
        def outcome(github_actions):
            with patch.dict(os.environ, {"GITHUB_ACTIONS": github_actions}):
                try:
                    measured_revision_or_skip(self)
                except unittest.SkipTest:
                    return "skip"
                except AssertionError as e:
                    return str(e)
            return "returned"
        with patch.object(sf, "revision_available", return_value=False):
            self.assertEqual(outcome(""), "skip")
            self.assertIn("CI's checkout must fetch it", outcome("true"))

    def test_git_toplevel_keeps_a_trailing_blank(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td).resolve() / "checkout "
            repo.mkdir()
            subprocess.run(["git", "init", "-q", str(repo)], check=True)
            with patch.object(sf, "ROOT", repo):
                self.assertEqual(sf.git_toplevel(), str(repo))

    def test_patch_purity_rejects_checker_and_outside_src(self):
        for bad, msg in [
            ("--- a/src/Checker.ml\n+++ b/src/Checker.ml\n", "forbidden checker file"),
            ("--- a/src/Smt.ml\n+++ b/src/Smt.ml\n", "forbidden checker file"),
            ("--- a/src/SmtDecls.ml\n+++ b/src/SmtDecls.ml\n", "forbidden checker file"),
            ("--- a/src/./Checker.ml\n+++ b/src/./Checker.ml\n", "non-canonical patch target"),
            ("--- a/src/../src/Checker.ml\n+++ b/src/../src/Checker.ml\n", "non-canonical patch target"),
            ("--- a/bench/evaluate.py\n+++ b/bench/evaluate.py\n", "unsupported path"),
            ("--- a/src/dune\n+++ b/src/dune\n", "unsupported path"),
            ("", "modifies no files"),
        ]:
            with self.subTest(msg=msg), self.assertRaisesRegex(ValueError, msg):
                sf.parse_patch_targets(bad, "synthetic")

    def test_merge_rejects_incompatible_batch_provenance(self):
        with tempfile.TemporaryDirectory() as td:
            td = Path(td)
            rev = "a" * 40
            base = td / "baseline.csv"
            base.write_text(
                f"# invargent: {rev}\n# compiler_sha256: {'b' * 64}\n# main_sha256: {'c' * 64}\n"
                + ",".join(sf.BASELINE_FIELDS) + "\n",
                encoding="utf-8",
            )
            base_sha = sf.bytes_digest(base.read_bytes())
            man_sha, _ = sf.load_manifest()
            hdr = (
                f"# date: 2026-12-21T00:00:00\n# invargent: {rev}\n"
                f"# baseline_sha256: {base_sha}\n# manifest_sha256: {man_sha}\n"
                "# ocaml: 5.5.1\n# box: mac-studio\n# machine: m4\n# limits: L1\n"
            )
            b1 = td / "b1.csv"
            b2 = td / "b2.csv"
            b1.write_text(hdr + "# z3: Z3 version 5.4.1\n" + ",".join(sf.RESULT_FIELDS) + "\n", encoding="utf-8")
            b2.write_text(hdr + "# z3: Z3 version 4.13.0\n" + ",".join(sf.RESULT_FIELDS) + "\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "provenance z3 mismatch"):
                sf.merge_batches([b1, b2], base)

    def test_retry_exports_checks_fixture_and_signature(self):
        with tempfile.TemporaryDirectory() as td:
            td = Path(td)
            rev = "a" * 40
            base = td / "baseline.csv"
            base.write_text(
                f"# invargent: {rev}\n# compiler_sha256: {'b' * 64}\n# main_sha256: {'c' * 64}\n"
                + ",".join(sf.BASELINE_FIELDS) + "\n"
                f"p,sprint,,{'1' * 64},accepted,{'2' * 64},{'3' * 64},accepted,\n",
                encoding="utf-8",
            )
            base_sha = sf.bytes_digest(base.read_bytes())
            man_sha, entries = sf.load_manifest()
            fid = entries[0]["fault"]
            res = td / "results.csv"
            res.write_text(
                f"# invargent: {rev}\n# baseline_sha256: {base_sha}\n# manifest_sha256: {man_sha}\n"
                + ",".join(sf.RESULT_FIELDS) + "\n"
                f"{fid},p,accepted,{'4' * 64},{'5' * 64},sig_changed,yes,accepted,accepted_same,failed,,,\n",
                encoding="utf-8",
            )
            fake_progs = [("p", "sprint", "", "", "")]
            with (
                patch.object(sf.ev, "load_programs", return_value=fake_progs),
                patch.object(sf, "build_patched_binaries", return_value=(Path("probe"), Path("main"), "0", "0")),
                patch.object(sf.ev, "read_fixture", return_value=(b"let x = 1", "9" * 64)),
            ):
                with self.assertRaisesRegex(ValueError, "fixture or flags changed"):
                    sf.retry_exports(res, base, revision=rev)
            with (
                patch.object(sf.ev, "load_programs", return_value=fake_progs),
                patch.object(sf, "build_patched_binaries", return_value=(Path("probe"), Path("main"), "0", "0")),
                patch.object(sf.ev, "read_fixture", return_value=(b"let x = 1", "1" * 64)),
                patch.object(sf, "run_probe_on_source", return_value={
                    "off_verdict": "accepted", "off_sig_sha256": "8" * 64, "off_ml_sha256": "5" * 64,
                    "on_verdict": "accepted", "compile": "ok", "link": "ok", "runtime": "ok", "detail": "",
                }),
            ):
                with self.assertRaisesRegex(ValueError, "proposal signature changed"):
                    sf.retry_exports(res, base, revision=rev)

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

    def test_recheck_reads_the_given_ablation_table(self):
        with patch.object(sf, "run_ablation_other_type", return_value="") as run:
            for words, path in (([], str(sf.ABLATION_CSV)), (["--ablation-csv", "t.csv"], "t.csv")):
                with patch.object(sys, "argv", ["search_faults.py", "--ablation-other-type", *words]):
                    sf.main()
                run.assert_called_with(ablation_path=path)

    def test_select_ablation_other_type_preserves_four_cells(self):
        digest, cells = sf.select_ablation_other_type()
        self.assertEqual(len(digest), 64)
        self.assertEqual(
            [(p, t, s, f) for p, t, s, f, _, _ in cells],
            [
                ("affine_quarters", "sprint", "branch_packages", ""),
                ("liquid_bsearch2_simpler", "dsolve", "hidden_witness_bounds", ""),
                ("liquid_bsearch2_simpler", "dsolve", "all", ""),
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
        # The predicate overrides the boolean in both directions, so neither
        # input alone can decide whether run_fault_batch exports a change.
        r1 = sf.run_probe_on_source(sf.PROBE_EXE, src, [], export_predicate=lambda s, m: True)
        r2 = sf.run_probe_on_source(sf.PROBE_EXE, src, [], export_if_accepted=True,
                                    export_predicate=lambda s, m: False)
        self.assertEqual(r1["off_verdict"], "accepted")
        self.assertEqual(r1["on_verdict"], "accepted")
        self.assertEqual((r1["compile"], r1["link"], r1["runtime"]), ("ok", "ok", "ok"))
        self.assertEqual((r2["compile"], r2["link"], r2["runtime"]), ("", "", ""))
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

    def test_proposal_is_the_same_for_options_stated_in_the_source(self):
        src = (sf.ROOT / "examples" / "issue2.gadt").read_bytes()
        options = ["-full_annot", "-keep_assert_false"]
        # The empty line keeps the locations equal.
        given = sf.run_probe_on_source(sf.PROBE_EXE, b"\n" + src, options)
        stated = sf.run_probe_on_source(
            sf.PROBE_EXE, f"#options {' '.join(options)}\n".encode() + src, [])
        self.assertEqual(given["on_verdict"], "accepted")
        self.assertEqual(stated, given)
        plain = sf.run_probe_on_source(sf.PROBE_EXE, b"\n" + src, options[1:])
        self.assertNotEqual(plain["off_ml_sha256"], given["off_ml_sha256"])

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


class CommandLine(unittest.TestCase):
    TEST = "ProbeExecution.test_cli_checked_distinguishes_same_vs_other_signature"

    @unittest.skipUnless(shutil.which("timeout"), "execution controls need GNU timeout")
    def test_named_test_runs_binaries_without_an_exe_suffix(self):
        with tempfile.TemporaryDirectory(prefix="it's ") as directory:
            probe, main = Path(directory, "probe"), Path(directory, "main")
            markers = write_wrapper(probe, sf.PROBE_EXE), write_wrapper(main, sf.MAIN_EXE)
            proc = run_suite(__file__, "--probe-bin", str(probe), "--main-bin", str(main), self.TEST)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertIn("Ran 1 test ", proc.stderr)
            for ran in markers:
                self.assertTrue(ran.exists(), f"the suite ran another binary: no {ran.name}")

    def test_missing_binary_is_refused_before_any_test(self):
        with tempfile.TemporaryDirectory() as directory:
            missing = Path(directory, "binary")
            for option in "--probe-bin", "--main-bin":
                with self.subTest(option=option):
                    proc = run_suite(__file__, option, str(missing), self.TEST)
                    self.assertEqual(proc.returncode, 2, proc.stderr)
                    self.assertIn(f"{option}: not an executable file: {missing}", proc.stderr)
                    self.assertNotIn("Ran ", proc.stderr)


if __name__ == "__main__":
    (probe_bin, main_bin), unittest_argv = take_binaries(
        sys.argv, "--probe-bin", "--main-bin")
    sf.PROBE_EXE = probe_bin or sf.PROBE_EXE
    sf.MAIN_EXE = main_bin or sf.MAIN_EXE
    unittest.main(argv=unittest_argv)

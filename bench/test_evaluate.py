#!/usr/bin/env python3
"""Smoke and regression tests for bench/evaluate.py and bench/floor_division.py.

Covers two fast benchmark programs (broader_guard and liquid_bcopy) in
default, --ablation, --recheck, --ablation-render, --entry any, and
--entry-any-render modes using z3 (spacer and spacer_int), one fast DSolve
program (liquid_bcopy) in floor_division.py, provenance headers and per-row
fixture hashes, fail-closed --recheck negative controls, and unit controls for
--entry any and --entry-any-render. The entry controls cover uncompared rows,
deeply nested Horn exports that exceed the comparison's recursion limit,
interrupted exports, and rendering legacy CSVs without structured diagnostics
or export notes. They also cover missing solvers, unpredicted unsat,
semicolon-bearing structured diagnostics, and malformed inputs. The suite
covers the pinned pre-witness diagnostic reader too.
Temporary outputs go to $RUNNER_TEMP when set.

Also covers row comparison across CSV schemas, export-only, reached-only and
single-pass runs with a supplied compiler, the main table's independently recorded verdicts, the
manifest rule that no dsolve or gadt row carries a type annotation on a
definition, toplevel or local, the manifest header's account of rows without a target,
manifest tag validation, exact-division control pairing and
CheckProgramFlags and CheckCyclicTags negative controls, `separate_precondition` ablation, `-no_cycles` and `cycle_written` ablation
over written direct cycles, ablation `budget_hints` extraction and recording,
`--reached-only` default-run reached counts, `--round-trip` and
`compare.py` diffs (including `--ablation` and `--ignore-strategies`),
`CheckProgramFlags --list` and `parity_tally.py` classification and CSV
diffing, target matching under the lexer's aliases (checked against
src/Lexer.mll), `evaluate.py` doctests, tool-output decoding and UTF-8 writers (including
locale independence, invalid UTF-8 on normal and timeout paths, binary Git
reads, `invargent_rev` dirty-tree scope and `unknown` revision, `parity_tally.load_fixtures`,
`bench/liquid/check.py`, `read_text`, and an AST guard over `evaluate.py`,
`parity_tally.py`, `liquid/check.py`, and `doc/icfp27/gen_numbers.py`), and CLI selection validation for
programs, tiers, solvers, recheck/render modes, `floor_division.py`, and
`setup.sh` (one-solver modes, unsupported-platform exit rules, and argument
refusal, run against stub tools on PATH). It also covers the scripts that build an
executable and run it, where the environment or a parent workspace redirects a plain
`dune build`, and the revision that `--no-build` records.
With CI's warning setting, the smoke wrappers read only lines beginning
with `ResourceWarning: unclosed file ` in `evaluate.py`, `floor_division.py`,
and `gen_numbers.py`'s stderr.
Outside scope: running the full benchmark manifest and live Eldarica and
Golem runs.
"""
import ast
import codecs
import collections
import concurrent.futures
import contextlib
import csv
import doctest
import gc
import glob
import gzip
import hashlib
import io
import json
import os
import random
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import textwrap
import types
import unittest
import warnings
import zipfile
from itertools import product
from pathlib import Path
from unittest import mock

sys.dont_write_bytecode = True

BENCH_DIR = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(BENCH_DIR)
COMPARE_PY = os.path.join(BENCH_DIR, "compare.py")
EVALUATE_PY = os.path.join(BENCH_DIR, "evaluate.py")
FLOOR_PY = os.path.join(BENCH_DIR, "floor_division.py")
GEN_NUMBERS_PY = os.path.join(ROOT, "doc", "icfp27", "gen_numbers.py")
LIQUID_CHECK_PY = os.path.join(BENCH_DIR, "liquid", "check.py")
PARITY_TALLY_PY = os.path.join(BENCH_DIR, "parity_tally.py")
SETUP_SH = os.path.join(BENCH_DIR, "setup.sh")
sys.path.insert(0, BENCH_DIR)
sys.path.insert(0, os.path.dirname(GEN_NUMBERS_PY))

from gen_numbers_test_support import run_gen_numbers_on_raw, run_gen_numbers_on_results  # noqa: E402

import certificate_search  # noqa: E402
import constraint_shapes  # noqa: E402
import evaluate  # noqa: E402
import floor_division  # noqa: E402
import gen_numbers  # noqa: E402
import guard_holes  # noqa: E402
import invariant_replay  # noqa: E402
import mutation_study  # noqa: E402
import parity_tally  # noqa: E402
import pre_witness  # noqa: E402
import regenerate  # noqa: E402
import search_faults  # noqa: E402

CHECK_FLAGS_EXE = os.path.join(ROOT, "_build", "default", "src", "CheckProgramFlags.exe")
CHECK_CYCLIC_EXE = os.path.join(ROOT, "_build", "default", "src", "CheckCyclicTags.exe")

SMOKE_PROGRAMS = ["broader_guard", "liquid_bcopy"]


def setUpModule():
    # The tests run the dev executables, and the --no-build runs time the release
    # compiler, which a plain `dune build` leaves out.
    evaluate.dune_build(check=True)
    evaluate.prepare_compiler()


ONE_RULE_HORN_HEADER = (
    "; Clauses: 1 rules, 0 queries.\n"
    "; Existential heads: 0.\n"
    "; Quantified bodies: 0.\n"
)

# A complete Horn export of one precondition and the signature it was
# inferred with, for tests that fake the compiler.
SYNTHETIC_HORN_EXPORT = (
    "; pre_f: description\n"
    "; Clauses: 1 rules, 1 queries.\n"
    "; Existential heads: 0.\n"
    "; Quantified bodies: 0.\n"
    "; Entries (-horn_entry inferred): f\n"
    "(assert (forall ((n Int)) (=> (>= n 0) (pre_f n))))\n"
    "(check-sat)\n"
)
SYNTHETIC_GADTI = "val f : ∀n[0 ≤ n]. Integer n → Integer n\n"
CHECKER_SUMMARY = "Checker: 7 obligations, 3 solver queries, 0.004s\n"

# The compiler options `parity_tally.py --add-flag` accepts. A new option goes
# here only if a tally run with it still classifies correctly: it may change
# how the compiler infers or checks, but not which files it reads or writes,
# what it prints, or which solver decides. Any other option goes to
# `parity_tally.RESERVED_FLAGS`.
SEARCH_AND_CHECKER_FLAGS = frozenset("""
    -auto -auto_timeout
    -keep_assert_false -allow_dead_code -force_no_dead_code
    -term_abduction_timeout -term_abduction_fail
    -convergence_step -iterations_timeout
    -num_abduction_rotations -num_prune_at -num_abduction_timeout
    -num_abduction_candidates -num_abduction_fail -num_search_rows
    -guard_abduction_work -no_num_abduction -more_general_num
    -affine_penalty -reward_constrn -complexity_penalty -concl_abd_penalty
    -abd_lin_thres_scaling -abd_pow_scaling
    -prefer_bound_to_local -prefer_bound_to_outer -only_off_by_1
    -same_with_assertions -stronger_pruning -richer_answers -prefer_guess
    -more_existential
    -postcond_rotations -postcond_opti_limit -postcond_subopti_limit
    -disable -no_cycles
    -check_rlimit
""".split())
# They annotate the generated OCaml, which the tally's `-no_ml` suppresses.
# Fixtures carry `-full_annot`, so the tally has to accept it.
ANNOTATION_FLAGS = frozenset(
    ("-full_annot", "-not_annotating_fun", "-annotating_letin", "-let_in_fallback"))


def temp_parent():
    parent = os.environ.get("RUNNER_TEMP")
    return parent if parent and os.path.isdir(parent) else None


def unbuilt_revision():
    """What --no-build records in this checkout, or in an unpacked artifact."""
    return evaluate.parse_header_meta(evaluate.toolchain(built=False))["invargent"]


def _locale_env(locale):
    env = {key: value for key, value in os.environ.items()
           if key != "LANG" and not key.startswith("LC_")}
    env.update(LC_ALL=locale, PYTHONUTF8="0", PYTHONCOERCECLOCALE="0")
    return env


read_text = evaluate.read_text


def read_csv_rows(path):
    _, _, rows = evaluate.read_csv_with_header(path)
    return rows


def run_compare(baseline, rerun, *extra_args):
    return subprocess.run(
        [sys.executable, "-B", COMPARE_PY, *extra_args, baseline, rerun],
        cwd=ROOT, capture_output=True, text=True, timeout=15,
    )


def run_bench(script, cli_args, env, *, timeout=180):
    proc = subprocess.run(
        [sys.executable, "-B", script] + cli_args,
        cwd=ROOT,
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout,
    )
    # A file finalizer can raise without changing the child's exit status.
    if any(line.startswith("ResourceWarning: unclosed file ")
           for line in proc.stderr.splitlines()):
        raise AssertionError(proc.stderr)
    return proc


def run_evaluate(cli_args, env=None):
    return run_bench(EVALUATE_PY, cli_args, env)


def run_floor(cli_args, env=None):
    return run_bench(FLOOR_PY, cli_args, env)


def _parse_tex_macros(tex_text):
    return dict(re.findall(r"\\newcommand\{\\N([A-Za-z]+)\}\{(.*)\}", tex_text))


def _gen_numbers_on_raw(tmp, raw_csv, *, out_name="out", env=None):
    proc, out_dir = run_gen_numbers_on_raw(
        tmp, raw_csv, out_name=out_name, env=env, script=GEN_NUMBERS_PY, cwd=ROOT
    )
    return proc, os.fspath(out_dir)


def _gen_numbers_on_rows(tmp, header, fieldnames, rows, *, out_name="out"):
    buf = io.StringIO()
    for h in header:
        buf.write("# " + h + "\n")
    w = csv.DictWriter(buf, fieldnames=fieldnames, extrasaction="ignore")
    w.writeheader()
    w.writerows(rows)
    return _gen_numbers_on_raw(tmp, buf.getvalue().encode("utf-8"), out_name=out_name)


class ManifestAnnotationTest(unittest.TestCase):
    def test_dsolve_and_gadt_rows_carry_no_annotations(self):
        rows = evaluate.load_programs()
        self.assertTrue(any(tier == "dsolve" for _, tier, _, _, _ in rows))
        self.assertTrue(any(tier == "gadt" for _, tier, _, _, _ in rows))
        offenders = evaluate.annotated_in_unannotated_tiers(rows)
        self.assertEqual(
            offenders,
            [],
            "dsolve/gadt rows must carry no definition type annotations: "
            + ", ".join(
                f"{name} ({tier}: {count})" for name, tier, count in offenders
            ),
        )

    def test_planted_annotation_in_dsolve_or_gadt_fails(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-annot-check-", dir=temp_parent()
        ) as examples_dir:
            fixtures = {
                "clean_dsolve": (
                    "datatype T : type\n"
                    "datacons C : T\n"
                    'external let ext : Int -> Int = "id"\n'
                    "(* let commented : Int = 0 *)\n"
                    'let s = "let quoted : Int = 0"\n'
                    "let id x = x\n"
                ),
                "planted_dsolve": (
                    "let rec loop : ∀n. Integer n -> Integer n = fun x -> loop x\n"
                ),
                "planted_gadt": (
                    "let f x : Int -> Int = x\n"
                ),
                "planted_local_dsolve": (
                    "let f x =\n"
                    "  let rec g : ∀n. Integer n -> Integer n = fun y -> y in\n"
                    "  g x\n"
                ),
                "allowed_sprint": (
                    "let f : Int -> Int = fun x -> x\n"
                ),
            }
            for name, src in fixtures.items():
                with open(
                    os.path.join(examples_dir, name + ".gadt"),
                    "w",
                    encoding="utf-8",
                ) as f:
                    f.write(src)
            rows = [
                ["clean_dsolve", "dsolve", "", "", ""],
                ["planted_dsolve", "dsolve", "", "", ""],
                ["planted_gadt", "gadt", "", "", ""],
                ["planted_local_dsolve", "dsolve", "", "", ""],
                ["allowed_sprint", "sprint", "", "", ""],
            ]
            self.assertEqual(
                evaluate.annotated_in_unannotated_tiers(rows, examples_dir=examples_dir),
                [("planted_dsolve", "dsolve", 1), ("planted_gadt", "gadt", 1),
                 ("planted_local_dsolve", "dsolve", 1)],
            )

    def test_annotated_in_unannotated_tiers_tracks_evaluate_examples(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-annot-examples-", dir=temp_parent()
        ) as custom_examples:
            with open(
                os.path.join(custom_examples, "only_custom_annot.gadt"),
                "w",
                encoding="utf-8",
            ) as f:
                f.write("let f : Int = 0\n")
            rows = [["only_custom_annot", "dsolve", "", "", ""]]
            # Patch evaluate.EXAMPLES alone (without passing examples_dir).
            with mock.patch.object(evaluate, "EXAMPLES", custom_examples):
                self.assertEqual(
                    evaluate.annotated_in_unannotated_tiers(rows),
                    [("only_custom_annot", "dsolve", 1)],
                )

    def test_unknown_tier_and_missing_fixture_fail_closed(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-annot-closed-", dir=temp_parent()
        ) as examples_dir:
            with self.assertRaisesRegex(ValueError, "unknown tier"):
                evaluate.annotated_in_unannotated_tiers(
                    [["p", "GADT", "", "", ""]], examples_dir=examples_dir
                )
            with self.assertRaisesRegex(ValueError, "empty program name"):
                evaluate.annotated_in_unannotated_tiers(
                    [["", "gadt", "", "", ""]], examples_dir=examples_dir
                )
            with self.assertRaises(FileNotFoundError):
                evaluate.annotated_in_unannotated_tiers(
                    [["missing_prog", "gadt", "", "", ""]], examples_dir=examples_dir
                )
            with self.assertRaises(FileNotFoundError):
                evaluate.annotated_in_unannotated_tiers(
                    [["missing_sprint", "sprint", "", "", ""]], examples_dir=examples_dir
                )

    def test_annotation_scanner_forms_and_exclusions(self):
        cases = [
            ("let f : Int = 0", 1),
            ("let rec f : ∀n. Integer n -> Integer n = fun x -> x", 1),
            ("let f x : Int -> Int = x", 1),
            ("let rec f (x, y) : (Int, Int) -> Int = x", 1),
            ("let (x, y) : (Int, Int) = (1, 2)", 1),
            ("let _ : Int = 0", 1),
            ("let ! : Void = x", 1),
            ("let(x,y): (Int, Int) = (1, 2)", 1),
            ("let\n  f\n  :\n  Int = 0", 1),
            ("(** doc *) let f : Int = 0", 1),
            ("let (* c *) rec (* c *) f (* c *) : Int = 0", 1),
            ("let g = 1 let f : Int = 0", 1),
            ("let f = my_external\nlet g : Int = 0", 1),
            ("let x = 0let f : Integer 1 = 1", 1),
            ("let x0let : Int = 0", 1),
            ("x0let : Int = 0", 0),
            ("let f' : Int = 0", 1),
            ('external let f : Int = "0"', 0),
            ('let x = 0external let f : Int = "0"', 0),
            ('external\n  let f : Int = "0"', 0),
            ('external (* c *) let f : Int = "0"', 0),
            ('external f : Int = "0"', 0),
            ('external type T : type = "t"', 0),
            ("datatype T : type", 0),
            ("datacons C : T", 0),
            ("type T = .. : type", 0),
            ("(* let f : Int = 0 *)", 0),
            ("(* outer (* let f : Int = 0 *) *)", 0),
            ("(**) Example: let f : Integer 0 = 0 *) let x = 0", 0),
            ("(* outer (**) let f : Int = 0 *) let x = 0", 0),
            ('let s = "let f : Int = 0"', 0),
            ("let f x = x\ndatatype T : type", 0),
            ("let outlet = 1", 0),
            ("let_x : Int = 0", 0),
            ("outlet : Int = 0", 0),
            ("let : Int = 0", 0),
        ]
        for src, expected in cases:
            with self.subTest(src=src):
                self.assertEqual(evaluate.annotations(src), expected)


class ManifestTargetTest(unittest.TestCase):
    def test_header_accounts_for_rows_without_a_target(self):
        """The header counts the rows of #38 and #261, and names the other seven."""
        manifest = read_text(os.path.join(ROOT, "bench", "programs.tsv"))
        header = " ".join(line.lstrip("# ") for line in manifest.splitlines()
                          if line.startswith("#"))
        rows = evaluate.load_programs()
        notes = {name: note for name, _, _, _, note in rows
                 if not os.path.exists(os.path.join(evaluate.EXAMPLES, name + ".gadti.target"))}
        unopened = {name for name, note in notes.items() if "(#38)" in note}
        unvalued = {name for name, note in notes.items() if "(#261)" in note}
        others = set(notes) - unopened - unvalued
        self.assertEqual([len(notes), len(unopened), len(unvalued), len(others)], [16, 6, 3, 7])
        for claim in ("Sixteen rows have no .gadti.target of their own",
                      "Six sprint examples lost their targets in #38",
                      "three examples that bind a call with let rec or generalize one at the "
                      "toplevel (#261)",
                      "Seven more rows have no target of their own"):
            self.assertIn(claim, header)
        listed = header.partition("Seven more rows")[2].partition("bench/evaluate.py records")[0]
        self.assertEqual({row[0] for row in rows} & set(re.findall(r"\w+", listed)), others)


class PreWitnessTest(unittest.TestCase):
    def test_archived_checker_rejection_headlines(self):
        cases = [
            ("Checker: the solver could not decide whether these conclusions hold "
             "[the solver ran out of its limit; see -check_rlimit]:", ("undecided", "")),
            ("Checker: the solver could not decide whether these conclusions hold "
             '[the solver answered unknown: (:reason-unknown "smt tactic failed', ("undecided", "")),
            ("Checker: these conclusions cannot hold together with the others sharing "
             "their choice of types:", ("refuted", "")),
            ("Checker: the branch ending in assert false is reachable: its premises do "
             "not contradict each other under the inferred types, in the arm at line 11, column 29",
             ("refuted", "")),
            ("Checker: the branch ending in assert false may be reachable: the solver could "
             "not show that its premises contradict each other, in the arm at line 11", None),
            ("Checker: 4 obligations fail:", None),
        ]
        for headline, expected in cases:
            with self.subTest(headline=headline):
                self.assertEqual(pre_witness.archived_verdict("checker rejects", headline), expected)


class CompareTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(dir=temp_parent())
        self.addCleanup(temp.cleanup)
        out = temp.name
        self.baseline = os.path.join(out, "baseline.csv")
        self.rerun = os.path.join(out, "rerun.csv")

    def compare(self, baseline, rerun, *extra_args):
        for path, content in ((self.baseline, baseline), (self.rerun, rerun)):
            with open(path, "w", encoding="utf-8") as f:
                f.write(content)
        return run_compare(self.baseline, self.rerun, *extra_args)

    def test_checker_and_answer_check_elapsed_columns_compare_as_timings(self):
        fields = ("answer_solves_time", "answer_solves_int_time",
                  "any_answer_solves_time", "any_answer_solves_int_time", "checker_time")
        header = "program,fixture_sha256,flags," + ",".join(fields) + "\n"
        proc = self.compare(header + "p,hash,,1.00,2.00,3.00,4.00,0.004\n",
                            header + "p,hash,,2.00,3.00,4.00,5.00,0.005\n")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("Pairs with timing differences: 1.", proc.stdout)
        self.assertIn("Only timings changed.", proc.stdout)

    def test_profile_difference_is_reported_and_is_not_a_difference(self):
        table = "program,fixture_sha256,flags,infer_time\np,a,,{}\n"
        old, new = table.format("1.00"), "# profile: release\n" + table.format("0.80")
        proc = self.compare(old, new, "--fail-on-diff")
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn("Build profile changed: None -> 'release'. The times are not comparable.",
                      proc.stdout)
        self.assertIn("Only timings changed.", proc.stdout)
        self.assertNotIn("Build profile", self.compare(new, new).stdout)

    def test_an_unverified_revision_is_reported_and_is_not_a_difference(self):
        table = "# invargent: abc{}\nprogram,fixture_sha256,flags,verdict\np,a,,accepts\n"
        proc = self.compare(table.format(""), table.format(evaluate.UNVERIFIED_REV),
                            "--fail-on-diff")
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn("abc" + evaluate.UNVERIFIED_REV, proc.stdout)

    def test_schema_difference_compares_shared_fields_by_variant(self):
        baseline = (
            "# invargent: abc\n# archive: def:bench/results/results.csv\n"
            "program,variant,fixture_sha256,flags,checker_verdict,predicates,"
            "verdict_source,note\n"
            "p,x,a,-no_check,refuted,3,archive,\n"
            "p,y,b,,accepted,1,archive,\n"
            "p,retired,c,,accepted,1,archive,\n"
        )
        rerun = (
            "program,variant,fixture_sha256,flags,checker_verdict,predicates,infer_time\n"
            "p,y,b,,accepted,1,0.10\n"
            "p,new,d,,accepted,1,0.10\n"
            "p,x,z,,accepted,2,0.20\n"
        )
        proc = self.compare(baseline, rerun)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        for item in (
            "archive: def:bench/results/results.csv",
            "Baseline-only columns: note, verdict_source",
            "Rerun-only columns: infer_time",
            "Baseline only: p [retired]",
            "Rerun only: p [new]",
            "p [x] (baseline verdict source: archive)",
            "input changed: fixture_sha256 ('a' -> 'z')",
            "input changed: flags ('-no_check' -> '')",
            "verdict changed: checker_verdict ('refuted' -> 'accepted')",
            "field changed: predicates ('3' -> '2')",
            "Paired rows: 2. Unpaired rows: 2.",
        ):
            self.assertIn(item, proc.stdout)
        self.assertNotIn("p [y]", proc.stdout)
        self.assertNotIn("Only timings changed", proc.stdout)

    def test_signature_difference_and_legacy_results(self):
        header = "program,flags,fixture_sha256,invargent,expected_type"
        row = "p,,a,accepts,no"
        legacy = f"{header}\n{row}\n"
        first = f"{header},signature_sha256\n{row},{'a' * 64}\n"
        second = f"{header},signature_sha256\n{row},{'b' * 64}\n"

        proc = self.compare(first, second)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("field changed: signature_sha256", proc.stdout)
        self.assertIn("non-timing differences: 1.", proc.stdout)

        proc = self.compare(legacy, second)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("Rerun-only columns: signature_sha256", proc.stdout)
        self.assertIn("non-timing differences: 0.", proc.stdout)

    def test_reference_target_difference_and_legacy_results(self):
        header = "program,flags,fixture_sha256,signature_sha256,expected_type"
        row = f"p,,{'a' * 64},{'b' * 64}"
        ref_header = f"{header},reference_target,reference_sha256"
        digest = "c" * 64
        before = f"{ref_header}\n{row},no,p.gadti.target,{digest}\n"
        after = f"{ref_header}\n{row},yes,p_annotated.gadti.target,{digest}\n"

        proc = self.compare(before, after)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("input changed: reference_target "
                      "('p.gadti.target' -> 'p_annotated.gadti.target')", proc.stdout)
        self.assertIn("verdict changed: expected_type ('no' -> 'yes')", proc.stdout)
        self.assertNotIn("field changed: signature_sha256", proc.stdout)

        proc = self.compare(f"{header}\n{row},yes\n", after)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("Rerun-only columns: reference_sha256, reference_target", proc.stdout)
        self.assertIn("non-timing differences: 0.", proc.stdout)

    def test_reference_target_only_difference(self):
        header = ("program,flags,fixture_sha256,signature_sha256,expected_type,"
                  "reference_sha256,reference_target")
        row = f"p,,{'a' * 64},{'b' * 64},yes,{'c' * 64}"
        proc = self.compare(f"{header}\n{row},p.gadti.target\n",
                            f"{header}\n{row},p_annotated.gadti.target\n")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("input changed: reference_target "
                      "('p.gadti.target' -> 'p_annotated.gadti.target')", proc.stdout)

    def test_reference_sha256_only_difference(self):
        header = ("program,flags,fixture_sha256,signature_sha256,expected_type,"
                  "reference_target,reference_sha256")
        row = f"p,,{'a' * 64},{'b' * 64},no,p.gadti.target"
        before, after = "c" * 64, "d" * 64
        proc = self.compare(f"{header}\n{row},{before}\n",
                            f"{header}\n{row},{after}\n")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn(f"input changed: reference_sha256 ({before!r} -> {after!r})",
                      proc.stdout)

    def test_recognized_timings_and_effective_flags(self):
        baseline = (
            "# ablation_flags: -no_check\n# strategies: joint_retry, affine_retry\n"
            "program,strategy,flags,fixture_sha256,time,baseline_time,any_spacer_int_time,outcome\n"
            "p,all,-x   -y,a,1,2,3,same\np,none,-x -y,a,1,2,3,accepts\n"
        )
        rerun = baseline.replace("-x   -y,a,1,2,3", "-x -y,a,4,5,6")
        rerun = rerun.replace("joint_retry, affine_retry", "affine_retry, joint_retry")
        proc = self.compare(baseline, rerun)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("Only timings changed.", proc.stdout)
        proc = self.compare(baseline, rerun.replace("-no_check", "-no_ml"))
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("input changed: ablation_flags ('-no_check' -> '-no_ml')", proc.stdout)
        self.assertNotIn("Only timings changed.", proc.stdout)
        proc = self.compare(baseline, rerun.replace("joint_retry", "guard_erasure"))
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("p [all]\n  input changed: strategies disabled by all", proc.stdout)
        self.assertNotIn("p [none]", proc.stdout)
        self.assertNotIn("Only timings changed.", proc.stdout)

    def test_different_run_limits_preclude_timing_only_summary(self):
        for field in ("limit", "limits"):
            with self.subTest(field=field):
                baseline = f"# {field}: 3 s\nprogram,flags,fixture_sha256,infer_time\np,,a,1\n"
                rerun = baseline.replace("3 s", "4 s").replace("a,1", "a,2")
                proc = self.compare(baseline, rerun)
                self.assertEqual(proc.returncode, 0, proc.stderr)
                self.assertIn(f"Run limits changed: {field} ('3 s' -> '4 s')", proc.stdout)
                self.assertNotIn("Only timings changed.", proc.stdout)

    def test_reached_verdict_label(self):
        header = (
            "# ablation_flags: -no_check -no_verif -no_ml -reached\n"
            "program,tier,verdict,time,reached,flags,fixture_sha256\n"
        )
        rows = (
            "p,sprint,accepts,0.10,guard_erasure,,h1\n"
            "q,sprint,accepts,0.20,cycle_written,,h2\n"
        )
        baseline = header + rows
        proc_same = self.compare(baseline, baseline.replace("0.10", "0.15"))
        self.assertEqual(proc_same.returncode, 0, proc_same.stderr)
        self.assertIn("Only timings changed.", proc_same.stdout)
        self.assertNotIn("input unknown: ablation_flags", proc_same.stdout)

        changed_verdict = header + rows.replace("p,sprint,accepts", "p,sprint,rejects")
        proc_verdict = self.compare(baseline, changed_verdict)
        self.assertEqual(proc_verdict.returncode, 0, proc_verdict.stderr)
        self.assertIn("verdict changed: verdict ('accepts' -> 'rejects')", proc_verdict.stdout)
        self.assertNotIn("field changed: verdict", proc_verdict.stdout)
        self.assertNotIn("Only timings changed.", proc_verdict.stdout)

    def test_reached_missing_ablation_flags_header(self):
        rows = (
            "p,sprint,accepts,0.10,guard_erasure,,h1\n"
            "q,sprint,accepts,0.20,cycle_written,,h2\n"
        )
        no_header = "program,tier,verdict,time,reached,flags,fixture_sha256\n" + rows
        proc_missing = self.compare(no_header, no_header)
        self.assertEqual(proc_missing.returncode, 0, proc_missing.stderr)
        self.assertEqual(proc_missing.stdout.count("input unknown: ablation_flags"), 2)
        self.assertIn("Pairs with input warnings or non-timing differences: 2.", proc_missing.stdout)
        self.assertNotIn("No row differences.", proc_missing.stdout)
        self.assertNotIn("Only timings changed.", proc_missing.stdout)

        with_header = "# ablation_flags: -no_check -no_verif -no_ml -reached\n" + no_header
        proc_one_missing = self.compare(with_header, no_header)
        self.assertEqual(proc_one_missing.returncode, 0, proc_one_missing.stderr)
        self.assertEqual(
            proc_one_missing.stdout.count(
                "input changed: ablation_flags ('-no_check -no_verif -no_ml -reached' -> '')"
            ),
            2,
        )
        self.assertEqual(proc_one_missing.stdout.count("input unknown: ablation_flags"), 2)
        self.assertNotIn("No row differences.", proc_one_missing.stdout)

    def test_search_header_reported_once_and_compares_common_searches(self):
        cols = (
            "program,in_suite,outcome,old_outcome,new_outcome,"
            "old_detail,new_detail,flags,fixture_sha256\n"
        )
        both_body = (
            cols
            + "p,active,same_type,accepts,accepts,,,,h1\n"
            + "q,active,same_type,accepts,accepts,,,,h2\n"
        )
        both = "# search: both\n" + both_body
        proc_same = self.compare(both, both)
        self.assertEqual(proc_same.returncode, 0, proc_same.stderr)
        self.assertNotIn("Search mode changed:", proc_same.stdout)
        self.assertIn("No row differences.", proc_same.stdout)

        # both vs new where the common search (new) and inputs match: reported once, 0 changed rows.
        one_new = (
            "# search: new\n"
            + cols
            + "p,active,accepts,,accepts,,,,h1\n"
            + "q,active,accepts,,accepts,,,,h2\n"
        )
        proc_both_new = self.compare(both, one_new)
        self.assertEqual(proc_both_new.returncode, 0, proc_both_new.stderr)
        self.assertEqual(
            proc_both_new.stdout.count(
                "Search mode changed: 'both' -> 'new' (comparing common search: new)"
            ),
            1,
        )
        self.assertIn("Pairs with input warnings or non-timing differences: 0.", proc_both_new.stdout)
        self.assertNotIn("old_outcome", proc_both_new.stdout)
        self.assertNotIn("verdict changed: outcome", proc_both_new.stdout)
        self.assertNotIn("No row differences.", proc_both_new.stdout)
        self.assertNotIn("Only timings changed.", proc_both_new.stdout)

        # both vs new where the common search genuinely changes verdict.
        one_new_changed = one_new.replace(
            "p,active,accepts,,accepts,,,,h1\n",
            "p,active,rejects,,rejects,,,,h1\n",
        )
        proc_common_verdict = self.compare(both, one_new_changed)
        self.assertEqual(proc_common_verdict.returncode, 0, proc_common_verdict.stderr)
        self.assertEqual(
            proc_common_verdict.stdout.count(
                "Search mode changed: 'both' -> 'new' (comparing common search: new)"
            ),
            1,
        )
        self.assertIn("verdict changed: new_outcome ('accepts' -> 'rejects')", proc_common_verdict.stdout)
        self.assertNotIn("old_outcome", proc_common_verdict.stdout)
        self.assertNotIn("verdict changed: outcome", proc_common_verdict.stdout)
        self.assertIn(
            "Pairs with input warnings or non-timing differences: 1.",
            proc_common_verdict.stdout,
        )

        # old vs new where inputs and mode-independent columns match: reported once, 0 changed rows.
        one_old = (
            "# search: old\n"
            + cols
            + "p,active,accepts,accepts,,,,,h1\n"
            + "q,active,accepts,accepts,,,,,h2\n"
        )
        # both vs old where the common search (old) and inputs match: reported once, 0 changed rows.
        proc_both_old = self.compare(both, one_old)
        self.assertEqual(proc_both_old.returncode, 0, proc_both_old.stderr)
        self.assertEqual(
            proc_both_old.stdout.count(
                "Search mode changed: 'both' -> 'old' (comparing common search: old)"
            ),
            1,
        )
        self.assertIn("Pairs with input warnings or non-timing differences: 0.", proc_both_old.stdout)
        self.assertNotIn("new_outcome", proc_both_old.stdout)
        self.assertNotIn("new_detail", proc_both_old.stdout)
        self.assertNotIn("verdict changed: outcome", proc_both_old.stdout)
        self.assertNotIn("No row differences.", proc_both_old.stdout)
        self.assertNotIn("Only timings changed.", proc_both_old.stdout)

        # both vs old where the common search (old) genuinely changes verdict.
        one_old_changed = one_old.replace(
            "p,active,accepts,accepts,,,,,h1\n",
            "p,active,rejects,rejects,,,,,h1\n",
        )
        proc_both_old_verdict = self.compare(both, one_old_changed)
        self.assertEqual(proc_both_old_verdict.returncode, 0, proc_both_old_verdict.stderr)
        self.assertEqual(
            proc_both_old_verdict.stdout.count(
                "Search mode changed: 'both' -> 'old' (comparing common search: old)"
            ),
            1,
        )
        self.assertIn(
            "verdict changed: old_outcome ('accepts' -> 'rejects')",
            proc_both_old_verdict.stdout,
        )
        self.assertNotIn("new_outcome", proc_both_old_verdict.stdout)
        self.assertNotIn("new_detail", proc_both_old_verdict.stdout)
        self.assertNotIn("verdict changed: outcome", proc_both_old_verdict.stdout)
        self.assertIn(
            "Pairs with input warnings or non-timing differences: 1.",
            proc_both_old_verdict.stdout,
        )

        proc_old_new = self.compare(one_old, one_new)
        self.assertEqual(proc_old_new.returncode, 0, proc_old_new.stderr)
        self.assertEqual(
            proc_old_new.stdout.count(
                "Search mode changed: 'old' -> 'new' "
                "(no common search; comparing inputs and mode-independent fields)"
            ),
            1,
        )
        self.assertIn("Pairs with input warnings or non-timing differences: 0.", proc_old_new.stdout)
        self.assertNotIn("No row differences.", proc_old_new.stdout)

        # old vs new still reports fixture input and mode-independent field changes.
        one_new_input = one_new.replace(
            "p,active,accepts,,accepts,,,,h1\n",
            "p,todo,accepts,,accepts,,,-no_check,h1\n",
        )
        proc_old_new_diff = self.compare(one_old, one_new_input)
        self.assertEqual(proc_old_new_diff.returncode, 0, proc_old_new_diff.stderr)
        self.assertIn("input changed: flags ('' -> '-no_check')", proc_old_new_diff.stdout)
        self.assertIn("field changed: in_suite ('active' -> 'todo')", proc_old_new_diff.stdout)
        self.assertIn(
            "Pairs with input warnings or non-timing differences: 1.",
            proc_old_new_diff.stdout,
        )

        # Missing # search: on one side reports once and fails closed (compares all columns).
        proc_legacy = self.compare(both_body, both)
        self.assertEqual(proc_legacy.returncode, 0, proc_legacy.stderr)
        self.assertEqual(proc_legacy.stdout.count("Search mode changed: None -> 'both'"), 1)
        self.assertIn("Pairs with input warnings or non-timing differences: 0.", proc_legacy.stdout)
        self.assertNotIn("No row differences.", proc_legacy.stdout)

        proc_legacy_mixed = self.compare(both_body, one_new)
        self.assertEqual(proc_legacy_mixed.returncode, 0, proc_legacy_mixed.stderr)
        self.assertEqual(proc_legacy_mixed.stdout.count("Search mode changed: None -> 'new'"), 1)
        self.assertIn("Pairs with input warnings or non-timing differences: 2.", proc_legacy_mixed.stdout)

        # Duplicate # search: header fails closed.
        dup = "# search: both\n# search: new\n" + both_body
        proc_dup = self.compare(both, dup)
        self.assertNotEqual(proc_dup.returncode, 0)
        self.assertIn("duplicate provenance header key 'search'", proc_dup.stderr)
        self.assertEqual(proc_dup.stdout, "")

    def test_missing_inputs_and_unknown_time_suffix(self):
        baseline = "program,fixture_sha256,custom_time\np,,1\n"
        proc = self.compare(baseline, baseline.replace(",1", ",2"))
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("input unknown: fixture_sha256", proc.stdout)
        self.assertIn("input unknown: flags", proc.stdout)
        self.assertIn("field changed: custom_time ('1' -> '2')", proc.stdout)
        self.assertNotIn("Only timings changed.", proc.stdout)

    def test_rejects_ambiguous_csv(self):
        for invalid, message in (
            ("program,program\np,p\n", "duplicate CSV columns"),
            ("program,variant\np,x\np,x\n", "duplicate row key"),
            ("program,variant\np\n", "malformed CSV row"),
            ('program,note\np,"incomplete\n', "unexpected end of data"),
        ):
            with self.subTest(invalid=invalid):
                proc = self.compare("program\np\n", invalid)
                self.assertNotEqual(proc.returncode, 0)
                self.assertIn(message, proc.stderr)
                self.assertEqual(proc.stdout, "")

    def test_ablation_sets_aside_removed_strategy_and_keeps_verdict_change(self):
        baseline = (
            "# ablation_flags: -no_check\n"
            "# strategies: a, b, c\n"
            "program,strategy,flags,fixture_sha256,outcome,baseline,first_outcome,detail,time\n"
            'p,none,,h1,accepts,accepts,,"reached: a,b",0.10\n'
            "p,a,,h1,same,accepts,,,0.10\n"
            "p,b,,h1,same,accepts,,,0.10\n"
            "p,all,,h1,same,accepts,,,0.10\n"
        )
        rerun = (
            "# ablation_flags: -no_check\n"
            "# strategies: b, c\n"
            "program,strategy,flags,fixture_sha256,outcome,baseline,first_outcome,detail,time\n"
            'p,none,,h1,accepts,accepts,,"reached: b",0.20\n'
            "p,b,,h1,rejects,accepts,,,0.20\n"
            "p,all,,h1,same,accepts,,,0.20\n"
        )
        proc = self.compare(baseline, rerun, "--ablation", "--ignore-strategies", "a")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("Strategies set aside: a (dropped 1 rows: 1 baseline, 0 rerun)", proc.stdout)
        self.assertNotIn("Strategies changed:", proc.stdout)
        self.assertNotIn("Baseline only: p [a]", proc.stdout)
        self.assertNotIn("p [none]", proc.stdout)
        self.assertNotIn("p [all]", proc.stdout)
        self.assertIn("p [b]\n  verdict changed: outcome ('same' -> 'rejects')", proc.stdout)
        self.assertIn("Paired rows: 3. Unpaired rows: 0.", proc.stdout)
        self.assertIn("Pairs with input warnings or non-timing differences: 1.", proc.stdout)

    def test_ablation_reached_delta_and_order_insensitivity(self):
        baseline = (
            "# ablation_flags: -no_check\n"
            "# strategies: a, b, c\n"
            "program,strategy,flags,fixture_sha256,outcome,detail\n"
            'p,none,,h1,accepts,"reached: a,b"\n'
            'q,none,,h2,accepts,"reached: b,a"\n'
        )
        rerun = (
            "# ablation_flags: -no_check\n"
            "# strategies: a, b, c\n"
            "program,strategy,flags,fixture_sha256,outcome,detail\n"
            'p,none,,h1,accepts,"reached: b,c"\n'
            'q,none,,h2,accepts,"reached: a,b"\n'
        )
        proc = self.compare(baseline, rerun, "--ablation")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("p [none]\n  reached changed: gained c; lost a", proc.stdout)
        self.assertNotIn("q [none]", proc.stdout)
        self.assertIn("Pairs with input warnings or non-timing differences: 1.", proc.stdout)

        # Pure reordering on both rows leaves no differences.
        same_set = (
            "# ablation_flags: -no_check\n"
            "# strategies: a, b, c\n"
            "program,strategy,flags,fixture_sha256,outcome,detail\n"
            'p,none,,h1,accepts,"reached: b,a"\n'
            'q,none,,h2,accepts,"reached: a,b"\n'
        )
        proc_same = self.compare(baseline, same_set, "--ablation")
        self.assertEqual(proc_same.returncode, 0, proc_same.stderr)
        self.assertIn("No row differences.", proc_same.stdout)

    def test_reached_sets_across_table_formats(self):
        ablation = (
            "# ablation_mode: reached\n"
            "program,tier,strategy,outcome,time,baseline,baseline_time,detail,"
            "budget_hints,flags,fixture_sha256,tags\n"
            'p,sprint,none,accepts,1,accepts,1,"reached: joint_retry,affine_retry",,,hp,\n'
            'p,sprint,joint_retry,same,1,accepts,1,"ignored detail",,,hp,\n'
            "q,sprint,none,timeout,3,timeout,3,reached: unknown,,,hq,\n"
            "r,sprint,none,accepts,1,accepts,1,reached: ,,,hr,\n"
        )
        reached = (
            "program,tier,verdict,time,reached,signature_sha256,detail,flags,fixture_sha256,tags\n"
            'p,sprint,accepts,2,"affine_retry,joint_retry",sig,,,hp,\n'
            "q,sprint,timeout,3,unknown,,,,hq,\n"
            "r,sprint,accepts,1,,sig,,,hr,\n"
        )
        flags = ("--reached-sets", "--fail-on-diff")
        for base, head in ((ablation, reached), (reached, ablation)):
            proc = self.compare(base, head, *flags)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertIn("Paired programs: 3. Unpaired programs: 0. Changed reached sets: 0.",
                          proc.stdout)

        changed = reached.replace("joint_retry", "branch_packages")
        changed = changed.replace(",unknown,", ",,")
        changed = changed.replace("\nr,", "\ns,")
        proc = self.compare(ablation, changed, *flags)
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("p: reached changed: gained branch_packages; lost joint_retry", proc.stdout)
        self.assertIn("q: reached changed: unknown -> empty set", proc.stdout)
        self.assertIn("Baseline only: r", proc.stdout)
        self.assertIn("Rerun only: s", proc.stdout)
        self.assertEqual(self.compare(ablation, changed, "--reached-sets").returncode, 0)

    def test_reached_sets_refuses_invalid_evidence(self):
        ablation = "program,strategy,detail\np,none,reached: \n"
        reached = "program,reached\np,\n"
        cases = (
            (ablation, ablation, "requires one reached-only CSV and one ablation CSV"),
            (ablation, "program,verdict\np,accepts\n", "expected reached-only CSV or ablation"),
            (ablation, reached + "p,unknown\n", "duplicate row key: p"),
            (ablation, 'program,reached\np,"unknown,a"\n', "malformed reached set"),
            (ablation.replace("reached: ", "unsolved"), reached, "malformed reached set"),
            (ablation.replace("reached: ", '"reached: a,,b"'), reached,
             "malformed reached set"),
        )
        for before, after, diagnostic in cases:
            with self.subTest(diagnostic=diagnostic):
                proc = self.compare(before, after, "--reached-sets")
                self.assertEqual(proc.returncode, 2, proc.stderr)
                self.assertIn(diagnostic, proc.stderr)

    def test_reached_sets_requires_each_ablation_default(self):
        ablation = ("program,strategy,detail\np,none,reached: \n"
                    "q,joint_retry,ignored detail\n")
        reached = "program,reached\np,\n"
        proc = self.compare(ablation, reached, "--reached-sets", "--fail-on-diff")
        self.assertEqual(proc.returncode, 2, proc.stderr)
        self.assertIn("missing ablation none rows for q", proc.stderr)
        self.assertEqual(proc.stdout, "")

    def test_ablation_reports_strategy_metadata_change_once(self):
        baseline = (
            "# ablation_flags: -no_check\n"
            "# strategies: a, b\n"
            "program,strategy,flags,fixture_sha256,outcome\n"
            "p,all,,h1,same\n"
            "q,all,,h2,same\n"
        )
        rerun = (
            "# ablation_flags: -no_check\n"
            "# strategies: b, c\n"
            "program,strategy,flags,fixture_sha256,outcome\n"
            "p,all,,h1,same\n"
            "q,all,,h2,same\n"
        )
        proc = self.compare(baseline, rerun, "--ablation")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertEqual(proc.stdout.count("Strategies changed: added c; removed a"), 1)
        self.assertNotIn("strategies disabled by all", proc.stdout)
        self.assertNotIn("p [all]", proc.stdout)
        self.assertNotIn("q [all]", proc.stdout)
        self.assertNotIn("No row differences.", proc.stdout)

    def test_ablation_unknown_reached_and_invalid_flags(self):
        baseline = (
            "# ablation_flags: -no_check\n"
            "# strategies: a, b\n"
            "program,strategy,flags,fixture_sha256,outcome,detail\n"
            'p,none,,h1,timeout,"reached: unknown"\n'
        )
        rerun = (
            "# ablation_flags: -no_check\n"
            "# strategies: a, b\n"
            "program,strategy,flags,fixture_sha256,outcome,detail\n"
            'p,none,,h1,accepts,"reached: a,b"\n'
        )
        proc = self.compare(baseline, rerun, "--ablation", "--ignore-strategies", "a")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("field changed: detail ('reached: unknown' -> 'reached: b')", proc.stdout)
        self.assertIn("verdict changed: outcome ('timeout' -> 'accepts')", proc.stdout)
        self.assertNotIn("Warning: set-aside strategies not present", proc.stdout)

        typo = self.compare(baseline, rerun, "--ablation", "--ignore-strategies", "typo_strat")
        self.assertEqual(typo.returncode, 0, typo.stderr)
        self.assertIn(
            "Warning: set-aside strategies not present in either table: typo_strat",
            typo.stdout,
        )

        for args, message in (
            (("--ignore-strategies", "a"), "--ignore-strategies requires --ablation"),
            (("--ablation", "--ignore-strategies", "none"), "reserved ablation row"),
            (("--ablation", "--ignore-strategies", "all"), "reserved ablation row"),
            (("--ablation", "--ignore-strategies", "a,,b"), "malformed strategy name"),
        ):
            with self.subTest(args=args):
                bad = self.compare(baseline, rerun, *args)
                self.assertNotEqual(bad.returncode, 0)
                self.assertIn(message, bad.stderr)

        non_ablation = "program,flags,fixture_sha256,invargent\np,,h1,accepts\n"
        bad_schema = self.compare(non_ablation, non_ablation, "--ablation")
        self.assertNotEqual(bad_schema.returncode, 0)
        self.assertIn("strategy column", bad_schema.stderr)

    def test_ablation_mode_header_reported_once(self):
        body = (
            "# ablation_flags: -no_check\n"
            "# strategies: a\n"
            "program,strategy,flags,fixture_sha256,outcome,detail,time\n"
            'p,none,,h1,accepts,"reached: a",0.10\n'
            "p,a,,h1,same,,0.10\n"
            'q,none,,h2,accepts,"reached: a",0.20\n'
            "q,a,,h2,same,,0.20\n"
        )
        reached = "# ablation_mode: reached\n" + body
        full = "# ablation_mode: full\n" + body

        # Matching modes emit no mode warning and preserve summary lines.
        for extra_args in ((), ("--ablation",)):
            for mode_name, mode_csv in (("reached", reached), ("full", full)):
                with self.subTest(case="matching", mode=mode_name, extra_args=extra_args):
                    proc_same = self.compare(mode_csv, mode_csv, *extra_args)
                    self.assertEqual(proc_same.returncode, 0, proc_same.stderr)
                    self.assertNotIn("Ablation mode changed:", proc_same.stdout)
                    self.assertIn("No row differences.", proc_same.stdout)

                    proc_time = self.compare(
                        mode_csv, mode_csv.replace("0.10", "0.15"), *extra_args
                    )
                    self.assertEqual(proc_time.returncode, 0, proc_time.stderr)
                    self.assertNotIn("Ablation mode changed:", proc_time.stdout)
                    self.assertIn("Only timings changed.", proc_time.stdout)

        # Mismatched modes report once and suppress both summary lines.
        for extra_args in ((), ("--ablation",)):
            with self.subTest(case="mismatch_identical", extra_args=extra_args):
                proc_diff = self.compare(reached, full, *extra_args)
                self.assertEqual(proc_diff.returncode, 0, proc_diff.stderr)
                self.assertEqual(
                    proc_diff.stdout.count("Ablation mode changed: 'reached' -> 'full'"),
                    1,
                )
                self.assertIn(
                    "Pairs with input warnings or non-timing differences: 0.",
                    proc_diff.stdout,
                )
                self.assertNotIn("No row differences.", proc_diff.stdout)
                self.assertNotIn("Only timings changed.", proc_diff.stdout)

            with self.subTest(case="mismatch_timing", extra_args=extra_args):
                proc_timing = self.compare(
                    reached, full.replace("0.10", "0.15"), *extra_args
                )
                self.assertEqual(proc_timing.returncode, 0, proc_timing.stderr)
                self.assertEqual(
                    proc_timing.stdout.count("Ablation mode changed: 'reached' -> 'full'"),
                    1,
                )
                self.assertIn("Pairs with timing differences: 2.", proc_timing.stdout)
                self.assertNotIn("Only timings changed.", proc_timing.stdout)
                self.assertNotIn("No row differences.", proc_timing.stdout)

            # Missing # ablation_mode: on one side reports once and suppresses summary lines.
            with self.subTest(case="missing_one_side", extra_args=extra_args):
                proc_legacy = self.compare(body, reached, *extra_args)
                self.assertEqual(proc_legacy.returncode, 0, proc_legacy.stderr)
                self.assertEqual(
                    proc_legacy.stdout.count("Ablation mode changed: None -> 'reached'"), 1
                )
                self.assertNotIn("No row differences.", proc_legacy.stdout)
                self.assertNotIn("Only timings changed.", proc_legacy.stdout)

            # Duplicate # ablation_mode: header fails closed.
            with self.subTest(case="duplicate_header", extra_args=extra_args):
                dup = "# ablation_mode: reached\n# ablation_mode: full\n" + body
                proc_dup = self.compare(reached, dup, *extra_args)
                self.assertNotEqual(proc_dup.returncode, 0)
                self.assertIn("duplicate provenance header key 'ablation_mode'", proc_dup.stderr)
                self.assertEqual(proc_dup.stdout, "")

    def test_fail_on_diff_exit_status_and_changed_reach_set_controls(self):
        base_csv = (
            "# limit: InvarGenT 180 s\n"
            "program,flags,fixture_sha256,invargent,signature_sha256,infer_time,"
            "reference_target,reference_sha256\n"
            f"p,,{'a' * 64},accepts,{'b' * 64},0.10,p.gadti.target,{'c' * 64}\n"
            f"q,,{'d' * 64},accepts,{'e' * 64},0.20,q.gadti.target,{'f' * 64}\n"
        )
        # Identical and timing-only runs exit 0 under --fail-on-diff.
        proc_same = self.compare(base_csv, base_csv, "--fail-on-diff")
        self.assertEqual(proc_same.returncode, 0, proc_same.stderr)
        self.assertIn("No row differences.", proc_same.stdout)

        proc_timing = self.compare(
            base_csv, base_csv.replace(",0.10,", ",0.25,"), "--fail-on-diff"
        )
        self.assertEqual(proc_timing.returncode, 0, proc_timing.stderr)
        self.assertIn("Only timings changed.", proc_timing.stdout)

        # Non-timing field, verdict, input, missing-row, schema, and limit changes
        # exit 0 by default and exit 1 under --fail-on-diff.
        cases = (
            ("signature_change", base_csv.replace("b" * 64, "1" * 64),
             "field changed: signature_sha256"),
            ("verdict_change", base_csv.replace(",accepts," + "b" * 64, ",rejects,"),
             "verdict changed: invargent ('accepts' -> 'rejects')"),
            ("reference_sha_change", base_csv.replace("c" * 64, "2" * 64),
             "input changed: reference_sha256"),
            ("missing_rerun_row", "\n".join(base_csv.splitlines()[:-1]) + "\n",
             "Baseline only: q"),
            ("extra_rerun_row", base_csv + f"r,,{'0' * 64},accepts,{'9' * 64},0.30,,\n",
             "Rerun only: r"),
            ("limit_change", base_csv.replace("180 s", "60 s"),
             "Run limits changed: limit"),
            ("schema_change",
             base_csv.replace("reference_sha256\n", "reference_sha256,extra\n")
                     .replace("c" * 64 + "\n", "c" * 64 + ",x\n")
                     .replace("f" * 64 + "\n", "f" * 64 + ",y\n"),
             "Rerun-only columns: extra"),
        )
        for label, mutated, expected in cases:
            with self.subTest(case=label):
                default_proc = self.compare(base_csv, mutated)
                self.assertEqual(default_proc.returncode, 0, default_proc.stderr)
                self.assertIn(expected, default_proc.stdout)
                fail_proc = self.compare(base_csv, mutated, "--fail-on-diff")
                self.assertEqual(fail_proc.returncode, 1, fail_proc.stderr)
                self.assertIn(expected, fail_proc.stdout)

        # Changed-reach-set control (reached.csv): exit 0 by default, exit 1 with --fail-on-diff.
        reached_base = (
            "# ablation_flags: -no_check -no_verif -no_ml -reached\n"
            "program,tier,verdict,time,reached,signature_sha256,detail,flags,fixture_sha256,tags\n"
            f'p,sprint,accepts,0.10,"a,b",{"b" * 64},,,{"a" * 64},\n'
        )
        reached_changed = reached_base.replace('"a,b"', '"a,c"')
        self.assertEqual(self.compare(reached_base, reached_changed).returncode, 0)
        rc_proc = self.compare(reached_base, reached_changed, "--fail-on-diff")
        self.assertEqual(rc_proc.returncode, 1, rc_proc.stderr)
        self.assertIn("field changed: reached ('a,b' -> 'a,c')", rc_proc.stdout)

        # Changed-reach-set control (--ablation): gained/lost fails; pure reorder passes;
        # setting aside a removed strategy clears the diff.
        ab_base = (
            "# ablation_flags: -no_check\n"
            "# ablation_mode: single-pass\n"
            "# strategies: a, b, c\n"
            "program,strategy,flags,fixture_sha256,outcome,detail,time\n"
            'p,none,,h1,accepts,"reached: a,b",0.10\n'
            "p,a,,h1,same,,0.10\n"
            "p,b,,h1,same,,0.10\n"
            "p,all,,h1,same,,0.10\n"
        )
        ab_reordered = ab_base.replace('"reached: a,b"', '"reached: b,a"').replace("0.10", "0.20")
        proc_reorder = self.compare(ab_base, ab_reordered, "--ablation", "--fail-on-diff")
        self.assertEqual(proc_reorder.returncode, 0, proc_reorder.stderr)
        self.assertIn("Only timings changed.", proc_reorder.stdout)

        ab_reach_diff = ab_base.replace('"reached: a,b"', '"reached: b,c"')
        proc_reach = self.compare(ab_base, ab_reach_diff, "--ablation", "--fail-on-diff")
        self.assertEqual(proc_reach.returncode, 1, proc_reach.stderr)
        self.assertIn("p [none]\n  reached changed: gained c; lost a", proc_reach.stdout)

        ab_removed_a = (
            "# ablation_flags: -no_check\n"
            "# ablation_mode: single-pass\n"
            "# strategies: b, c\n"
            "program,strategy,flags,fixture_sha256,outcome,detail,time\n"
            'p,none,,h1,accepts,"reached: b",0.20\n'
            "p,b,,h1,same,,0.20\n"
            "p,all,,h1,same,,0.20\n"
        )
        proc_unignored = self.compare(ab_base, ab_removed_a, "--ablation", "--fail-on-diff")
        self.assertEqual(proc_unignored.returncode, 1, proc_unignored.stderr)
        proc_ignored = self.compare(
            ab_base, ab_removed_a, "--ablation", "--ignore-strategies", "a", "--fail-on-diff"
        )
        self.assertEqual(proc_ignored.returncode, 0, proc_ignored.stderr)
        self.assertIn("Only timings changed.", proc_ignored.stdout)

        # Single-pass vs reached ablation mode mismatch fails under --fail-on-diff.
        ab_reached_mode = ab_base.replace("ablation_mode: single-pass", "ablation_mode: reached")
        proc_mode = self.compare(ab_reached_mode, ab_base, "--ablation", "--fail-on-diff")
        self.assertEqual(proc_mode.returncode, 1, proc_mode.stderr)
        self.assertIn("Ablation mode changed: 'reached' -> 'single-pass'", proc_mode.stdout)

        # Unavailable input provenance fails closed under --fail-on-diff (exits 0 by default).
        no_inputs = "program,verdict,time\np,accepts,0.10\n"
        self.assertEqual(self.compare(no_inputs, no_inputs).returncode, 0)
        proc_unknown = self.compare(no_inputs, no_inputs, "--fail-on-diff")
        self.assertEqual(proc_unknown.returncode, 1, proc_unknown.stderr)
        self.assertIn("input unknown: fixture_sha256", proc_unknown.stdout)
        self.assertIn("input unknown: flags", proc_unknown.stdout)


class ResultsMarkdownTest(unittest.TestCase):
    def test_checker_answer_and_solver_verdicts(self):
        result = dict(program="liquid_heapsort_heapify_simpler2", tier="dsolve",
                      invargent="accepts", checker_verdict="accepted",
                      checker_time="0.004", obligations="7", queries=1,
                      predicates=3, existential=0, answer_solves="passes",
                      answer_solves_int="undecided", spacer="timeout")
        args = types.SimpleNamespace(infer_timeout=180, chc_timeout=60)
        with mock.patch.object(evaluate, "dsolve_table", return_value={}), \
             mock.patch.object(evaluate, "liquidhaskell_table", return_value={}):
            md = evaluate.markdown([result], ["spacer", "spacer_int"], [], args)
        _, table = md.split("## Programs\n", 1)
        header, _, row = table.strip().splitlines()
        cells = dict(zip(
            (c.strip() for c in header.strip("|").split(" | ")),
            (c.strip() for c in row.strip("|").split(" | ")),
        ))
        self.assertEqual(cells["program"], "liquid_heapsort_heapify_simpler2")
        self.assertEqual(cells["checker verdict"], "accepted")
        self.assertEqual(cells["checker (s)"], "0.004")
        self.assertEqual(cells["obligations"], "7")
        self.assertEqual(cells["existential heads"], "0")
        self.assertEqual(cells["answer solves clauses"], "passes")
        self.assertEqual(cells["answer solves clauses (Int)"], "undecided")
        self.assertEqual(cells["spacer"], "timeout")

    def test_ablation_tables_escape_cells(self):
        # Every cell in both ablation.md tables goes through markdown_cell,
        # escaping backslashes before pipes so `\|` renders as `\\\|`.
        strat = r"strat\a|b\|c"
        desc = r"proposes a \ b | c \| d"
        prog = r"prog\a|b\|c"
        tier = r"tier\1|2\|3"
        verdict = r"accepts \ | \|"
        outcome = r"rejects \ | \|"
        first_outcome = r"timeout \ | \|"
        nc_outcome = r"nc \ | \|"
        all_outcome = r"all \ | \|"

        with tempfile.TemporaryDirectory(
            prefix="invargent-ablation-escape-", dir=temp_parent()
        ) as scratch:
            csv_path = os.path.join(scratch, "ablation.csv")
            cols = list(evaluate.ABLATION_REQUIRED_COLS) + ["first_outcome"]
            with open(csv_path, "w", encoding="utf-8", newline="") as f:
                f.write("# invargent: deadbeef\n")
                f.write(f"# strategies: {strat}\n")
                w = csv.DictWriter(f, fieldnames=cols)
                w.writeheader()
                base_row = {
                    "program": prog,
                    "tier": tier,
                    "time": "0.10",
                    "baseline": verdict,
                    "baseline_time": "0.10",
                    "detail": "",
                    "budget_hints": "",
                    "flags": "",
                    "fixture_sha256": "abc",
                    "tags": "",
                    "first_outcome": "",
                }
                w.writerow({**base_row, "strategy": "none", "outcome": verdict,
                            "detail": f"reached: {strat}"})
                w.writerow({**base_row, "strategy": strat, "outcome": outcome,
                            "first_outcome": first_outcome})
                w.writerow({**base_row, "strategy": evaluate.NO_CYCLES_VARIANT,
                            "outcome": nc_outcome})
                w.writerow({**base_row, "strategy": "all", "outcome": all_outcome})

            fake_proc = types.SimpleNamespace(stdout=f"{strat} {desc}\n".encode("utf-8"))
            with mock.patch.object(evaluate.subprocess, "run", return_value=fake_proc), \
                 contextlib.redirect_stderr(io.StringIO()):
                evaluate.render_ablation(
                    scratch, ["invargent: deadbeef", f"strategies: {strat}"]
                )
            md = evaluate.read_text(os.path.join(scratch, "ablation.md"))

        self.assertIn(
            "## Strategies\n\n"
            "| strategy | what it proposes | programs reaching it | programs changed | changes |\n"
            "|---|---|---|---|---|\n"
            r"| strat\\a\|b\\\|c | proposes a \\ b \| c \\\| d | 1 | 1 "
            r"| prog\\a\|b\\\|c (rejects \\ \| \\\|, rechecked: first timeout \\ \| \\\|) |"
            "\n"
            r"| no_cycles | disable the Cycles plugin (-no_cycles) | 1 | 1 "
            r"| prog\\a\|b\\\|c (nc \\ \| \\\|) |"
            "\n"
            r"| all | every strategy off | 1 | 1 "
            r"| prog\\a\|b\\\|c (all \\ \| \\\|) |"
            "\n",
            md,
        )
        self.assertIn(
            "## Programs that change\n\n"
            "| program | tier | default run | time (s) | strategies it needs | no_cycles | all off |\n"
            "|---|---|---|---|---|---|---|\n"
            r"| prog\\a\|b\\\|c | tier\\1\|2\\\|3 | accepts \\ \| \\\| | 0.10 "
            r"| strat\\a\|b\\\|c (rejects \\ \| \\\|, rechecked: first timeout \\ \| \\\|) "
            r"| nc \\ \| \\\| | all \\ \| \\\| |"
            "\n",
            md,
        )


class ResultsProvenanceTest(unittest.TestCase):
    def test_checker_timing_formats(self):
        self.assertIsNone(evaluate.checker_timing(CHECKER_SUMMARY)["quantified"])
        current = CHECKER_SUMMARY.replace("queries,", "queries (1 quantified),")
        self.assertEqual(evaluate.checker_timing(current).groupdict(), {
            "obligations": "7", "queries": "3", "quantified": "1", "seconds": "0.004",
        })
        self.assertEqual(evaluate.checker_failure(current), (None, None))
        for out in (current.replace("1 quantified", "-1 quantified"),
                    current.replace("1 quantified", "1"), current + CHECKER_SUMMARY):
            with self.subTest(out=out), self.assertRaises(evaluate.ToolError):
                evaluate.checker_timing(out)

    def test_checked_success_requires_one_exact_summary(self):
        row = ("broader_guard", "sprint", "", "", "")
        args = types.SimpleNamespace(compiler=None, export_only=False, entry="inferred",
                                     infer_timeout=10, check_timeout=60000, keep=False)
        for out in ("", "  " + CHECKER_SUMMARY, CHECKER_SUMMARY.replace("004s", "004s extra"),
                    CHECKER_SUMMARY * 2):
            with self.subTest(out=out), mock.patch.object(evaluate, "run", return_value=(0, out, 1)):
                result = evaluate.evaluate(row, args, [])
                self.assertIn("expected one checker timing summary", result["tool_error"])

    def test_results_csv_records_normalized_inferred_signature_and_reference_provenance(self):
        signature = b" \nval f :\n\tInteger  0\n"
        digest = evaluate.signature_sha256("val f : Integer 0")
        outcomes = {
            "broader_guard": (0, "", signature),
            "liquid_bcopy": (0, "", None),
            "liquid_simplex_step_3": (0, "", signature),
            "erased_interval": (0, "", signature),
            "fixed_orbit": (2, "InvarGenT: Generated file fixed_orbit.gadti\n"
                            "Generated OCaml failed verification", signature),
            "moving_floor": (None, "InvarGenT: Generated file moving_floor.gadti.partial\n",
                             b"val f : \xe2"),
        }

        def fake_run(cmd, timeout, cwd):
            name = os.path.splitext(cmd[-1])[0]
            status, output, written = outcomes[name]
            self.assertIn("-time", cmd)
            if written is not None:
                with open(os.path.join(cwd, name + ".gadti"), "wb") as f:
                    f.write(written)
            return status, "Total time 0.001s\n" + CHECKER_SUMMARY + output, 0.01

        with tempfile.TemporaryDirectory(dir=temp_parent()) as out:
            argv = ["evaluate.py", "--no-build", "--jobs", "2", "--solvers", "",
                    "--out", out, *outcomes]
            with mock.patch.object(sys, "argv", argv), \
                 mock.patch.object(evaluate, "run", side_effect=fake_run), \
                 mock.patch.object(evaluate, "toolchain", return_value=[]), \
                 contextlib.redirect_stderr(io.StringIO()):
                evaluate.main()
            rows = {r["program"]: r for r in read_csv_rows(os.path.join(out, "results.csv"))}

        self.assertEqual(rows["broader_guard"]["invargent"], "accepts")
        self.assertEqual(rows["broader_guard"]["checker_time"], "0.004")
        self.assertEqual(rows["broader_guard"]["obligations"], "7")
        for name in ("fixed_orbit", "moving_floor"):
            self.assertEqual(rows[name]["checker_time"], "")
            self.assertEqual(rows[name]["obligations"], "")
        self.assertEqual(rows["broader_guard"]["expected_type"], "no")
        self.assertEqual(rows["broader_guard"]["reference_target"], "broader_guard.gadti.target")
        self.assertEqual(rows["broader_guard"]["signature_sha256"], digest)
        self.assertEqual(rows["liquid_bcopy"]["invargent"], "accepts")
        self.assertEqual(rows["liquid_bcopy"]["reference_target"], "liquid_bcopy.gadti.target")
        self.assertEqual(rows["liquid_bcopy"]["signature_sha256"], "")
        self.assertEqual(rows["liquid_simplex_step_3"]["reference_target"],
                         "liquid_simplex_step_3_annotated.gadti.target")
        self.assertEqual(rows["erased_interval"]["expected_type"], "no target")
        self.assertEqual(rows["erased_interval"]["reference_target"], "")
        self.assertEqual(rows["fixed_orbit"]["invargent"], "rejects")
        self.assertEqual(rows["fixed_orbit"]["reference_target"], "")
        self.assertEqual(rows["fixed_orbit"]["signature_sha256"], digest)
        self.assertEqual(rows["moving_floor"]["invargent"], "timeout")
        self.assertEqual(rows["moving_floor"]["reference_target"], "")
        self.assertEqual(rows["moving_floor"]["signature_sha256"], "")

        for name, row in rows.items():
            with self.subTest(program=name):
                target = row["reference_target"]
                path = Path(evaluate.EXAMPLES) / target
                expected = hashlib.sha256(path.read_bytes()).hexdigest() if target else ""
                self.assertEqual(row["reference_sha256"], expected)

    def test_lf_and_crlf_targets_match_expected_type_with_distinct_reference_sha256(self):
        lf_bytes = b"val f :\n  Integer 0\n"
        crlf_bytes = b"val f :\r\n  Integer 0\r\n"

        def fake_run(cmd, timeout, cwd):
            name = os.path.splitext(cmd[-1])[0]
            with open(os.path.join(cwd, name + ".gadti"), "wb") as f:
                f.write(b"val f : Integer 0\n")
            return 0, CHECKER_SUMMARY, 0.01

        with tempfile.TemporaryDirectory(dir=temp_parent()) as tmp:
            examples = Path(tmp) / "examples"
            out = Path(tmp) / "out"
            examples.mkdir()
            for name, raw in (("demo_lf", lf_bytes), ("demo_crlf", crlf_bytes)):
                (examples / f"{name}.gadt").write_bytes(b"let f = 0\n")
                (examples / f"{name}.gadti.target").write_bytes(raw)
            manifest = [
                ("demo_lf", "sprint", "", "", ""),
                ("demo_crlf", "sprint", "", "", ""),
            ]
            argv = [
                "evaluate.py", "--no-build", "--jobs", "1", "--solvers", "",
                "--out", str(out), "demo_lf", "demo_crlf",
            ]
            with mock.patch.object(sys, "argv", argv), \
                 mock.patch.object(evaluate, "EXAMPLES", str(examples)), \
                 mock.patch.object(evaluate, "load_programs", return_value=manifest), \
                 mock.patch.object(evaluate, "run", side_effect=fake_run), \
                 mock.patch.object(evaluate, "toolchain", return_value=[]), \
                 contextlib.redirect_stderr(io.StringIO()):
                evaluate.main()
            rows = {r["program"]: r for r in read_csv_rows(str(out / "results.csv"))}

        self.assertEqual(rows["demo_lf"]["expected_type"], "yes")
        self.assertEqual(rows["demo_crlf"]["expected_type"], "yes")
        self.assertEqual(rows["demo_lf"]["reference_sha256"], hashlib.sha256(lf_bytes).hexdigest())
        self.assertEqual(rows["demo_crlf"]["reference_sha256"], hashlib.sha256(crlf_bytes).hexdigest())
        self.assertNotEqual(rows["demo_lf"]["reference_sha256"], rows["demo_crlf"]["reference_sha256"])


class ToolchainTest(unittest.TestCase):
    def test_skipped_installed_solver_records_not_run(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-toolchain-", dir=temp_parent()
        ) as fake_bin:
            z3 = os.path.join(fake_bin, "z3")
            with open(z3, "w", encoding="utf-8") as f:
                f.write(f"#!{sys.executable}\nprint('Z3 version 5.4.1 - 64 bit')\n")
            os.chmod(z3, 0o755)

            trap = os.path.join(fake_bin, "eld-called")
            eld = os.path.join(fake_bin, "eld")
            with open(eld, "w", encoding="utf-8") as f:
                f.write(f"#!{sys.executable}\nopen({trap!r}, 'w').close()\n")
            os.chmod(eld, 0o755)

            # `golem` is absent from PATH; `eld` and `z3` are installed.
            with mock.patch.dict(os.environ, {"PATH": fake_bin}):
                tc = evaluate.toolchain(
                    ["spacer"],
                    compiler=os.path.join(fake_bin, "missing"),
                    revision="deadbeef",
                    ocaml_version="5.5.1",
                )
                entries = dict(line.split(": ", 1) for line in tc)
                self.assertEqual(entries["z3"], "Z3 version 5.4.1 - 64 bit")
                self.assertEqual(entries["spacer"], "Z3 version 5.4.1 - 64 bit")
                self.assertEqual(entries["spacer_int"], "not run")
                self.assertEqual(entries["eldarica"], "not run")
                self.assertEqual(entries["golem"], "not installed")
                self.assertFalse(os.path.exists(trap))

                tc_empty = evaluate.toolchain(
                    [],
                    compiler=os.path.join(fake_bin, "missing"),
                    revision="deadbeef",
                    ocaml_version="5.5.1",
                )
                empty_entries = dict(line.split(": ", 1) for line in tc_empty)
                self.assertEqual(empty_entries["spacer"], "not run")
                self.assertEqual(empty_entries["spacer_int"], "not run")
                self.assertEqual(empty_entries["eldarica"], "not run")
                self.assertEqual(empty_entries["golem"], "not installed")
                self.assertFalse(os.path.exists(trap))

                tc_none = evaluate.toolchain(
                    None,
                    compiler=os.path.join(fake_bin, "missing"),
                    revision="deadbeef",
                    ocaml_version="5.5.1",
                )
                none_entries = dict(line.split(": ", 1) for line in tc_none)
                for solver in evaluate.SOLVERS:
                    self.assertNotIn(solver, none_entries)


class ExportOnlyTest(unittest.TestCase):
    def test_compiler_follows_symlink_before_parent(self):
        with tempfile.TemporaryDirectory(dir=temp_parent()) as scratch:
            base = Path(scratch) / "base"
            cur = Path(scratch) / "cur"
            (base / "subdir").mkdir(parents=True)
            cur.mkdir()
            (cur / "link").symlink_to("../base/subdir")
            for directory, status in ((base, 0), (cur, 1)):
                compiler = directory / "Main.exe"
                compiler.write_text(f"#!/bin/sh\nexit {status}\n", encoding="utf-8")
                compiler.chmod(0o755)

            out = Path(scratch) / "results"
            proc = run_evaluate([
                "--export-only", "--compiler", str(cur / "link" / ".." / "Main.exe"),
                "--solvers", "", "--out", str(out), "broader_guard",
            ])
            self.assertEqual(proc.returncode, 0, proc.stderr)
            header, _, [row] = evaluate.read_csv_with_header(out / "export_only.csv")
            with self.subTest("execution"):
                self.assertEqual(row["invargent"], "accepts")
            with self.subTest("provenance"):
                meta = evaluate.parse_header_meta(header)
                self.assertEqual(meta["compiler_sha256"], evaluate.file_sha256(base / "Main.exe"))

    def test_compiler_rejects_broken_symlink_before_parent(self):
        with tempfile.TemporaryDirectory(dir=temp_parent()) as scratch:
            compiler = Path(scratch) / "Main.exe"
            compiler.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
            compiler.chmod(0o755)
            link = Path(scratch) / "link"
            link.symlink_to("missing/../Main.exe")
            out = Path(scratch) / "results"
            proc = run_evaluate([
                "--export-only", "--compiler", str(link), "--solvers", "",
                "--out", str(out), "broader_guard",
            ])
            self.assertEqual(proc.returncode, 2, proc.stderr)
            self.assertIn(f"compiler is not an executable file: {link}", proc.stderr)
            self.assertFalse(out.exists())

    def test_compiler_solver_error_fails_without_writing_table(self):
        with tempfile.TemporaryDirectory(dir=temp_parent()) as scratch:
            compiler = os.path.join(scratch, "supplied compiler")
            diagnostic = "Checker: the SMT solver `z3 -in` is not installed or not in PATH."
            with open(compiler, "w", encoding="utf-8") as f:
                f.write(f"#!{sys.executable}\nimport sys\n"
                        "sys.stdout.write('Checking broader_guard')\n"
                        f"sys.exit({diagnostic!r})\n")
            os.chmod(compiler, 0o755)
            out = os.path.join(scratch, "results")
            proc = run_evaluate([
                "--export-only", "--compiler", compiler, "--solvers", "",
                "--out", out, "broader_guard",
            ])
            self.assertEqual(proc.returncode, 1, proc.stderr)
            self.assertIn(f"error: broader_guard: {diagnostic}", proc.stderr)
            self.assertNotIn("checker rejects", proc.stderr)
            self.assertFalse(os.path.exists(out))

    def test_unsupported_horn_option_stops_export(self):
        with tempfile.TemporaryDirectory(dir=temp_parent()) as scratch:
            compiler = Path(scratch, "old-compiler")
            diagnostic = "invargent: unknown option '-horn'."
            compiler.write_text(f"""#!/bin/sh
echo "{diagnostic}" >&2
echo 'Usage: invargent [OPTIONS] source.gadt' >&2
exit 2
""", encoding="utf-8")
            compiler.chmod(0o755)
            out = Path(scratch, "results")
            proc = run_evaluate([
                "--export-only", "--compiler", str(compiler), "--solvers", "",
                "--out", str(out), "broader_guard",
            ])
            self.assertEqual(proc.returncode, 1, proc.stderr)
            self.assertIn(f"error: broader_guard: {diagnostic}", proc.stderr)
            self.assertFalse(out.exists())

    def test_option_errors_cover_missing_and_wrong_arguments(self):
        # OCaml's Arg prints these three forms, then the usage text, and exits 2.
        usage = "InvarGenT version 1.2. Usage: invargent[OPTIONS] source.gadt\n"
        for error in ("invargent: unknown option '-horn'.",
                      "invargent: option '-check_timeout' needs an argument.",
                      "invargent: wrong argument 'x'; option '-check_timeout' expects an integer."):
            with self.subTest(error=error):
                self.assertEqual(evaluate.cli_option_error("", error + "\n" + usage), error)
                # Output on stdout means option parsing is over.
                self.assertIsNone(evaluate.cli_option_error("p.gadt\n", error + "\n"))
        self.assertIsNone(evaluate.cli_option_error("", usage))

    def test_option_lookalike_preserves_inference_rejection(self):
        with tempfile.TemporaryDirectory(dir=temp_parent()) as scratch:
            compiler = Path(scratch, "supplied compiler")
            rejection = "No answer in num: numerical abduction failed"
            compiler.write_text(f"""#!/bin/sh
echo 'Checking broader_guard'
echo "invargent: unknown option '-horn'." >&2
echo '{rejection}' >&2
exit 2
""", encoding="utf-8")
            compiler.chmod(0o755)
            out = Path(scratch, "results")
            proc = run_evaluate([
                "--export-only", "--compiler", str(compiler), "--solvers", "",
                "--out", str(out), "broader_guard",
            ])
            self.assertEqual(proc.returncode, 0, proc.stderr)
            row, = read_csv_rows(out / "export_only.csv")
            self.assertEqual(row["invargent"], "rejects")
            self.assertEqual(row["detail"], rejection)

    def test_compiler_only_records_verdicts_and_complete_headers(self):
        with tempfile.TemporaryDirectory(dir=temp_parent()) as scratch:
            compiler = os.path.join(scratch, "supplied compiler")
            calls = os.path.join(scratch, "compiler.jsonl")
            with open(compiler, "w", encoding="utf-8") as f:
                f.write(f"#!{sys.executable}\n")
                f.write(textwrap.dedent(f"""\
                    import json
                    import sys
                    import time
                    from pathlib import Path

                    argv = sys.argv[1:]
                    if argv == ["-build_profile"]:
                        sys.exit(2)
                    with open({calls!r}, "a") as log:
                        log.write(json.dumps(argv) + "\\n")
                    program = Path(argv[-1]).stem
                    horn = Path(argv[argv.index("-horn") + 1])
                    counts = ("; pre_f: description\\n; Clauses: 2 rules, 3 queries.\\n"
                              "; Existential heads: 1.\\n; Quantified bodies: 0.\\n")
                    body = "(set-logic HORN)\\n"
                    diagnostic = {{
                        "affine_tag": "Checker: the solver could not decide whether these "
                                      "conclusions hold [the solver ran out of its limit; "
                                      "see -check_rlimit]:",
                        "avl_tree": "Checker: 4 obligations fail:",
                        "binary_plus": "Checker: these conclusions cannot hold together "
                                       "with the others sharing their choice of types:",
                        "binomial_heap": "Checker: [refuted] rejection from supplied compiler",
                    }}.get(program)
                    if diagnostic:
                        print(diagnostic)
                        sys.exit(1)
                    if program == "binary_upper_bound":
                        sys.exit(0)
                    if program == "liquid_bcopy":
                        time.sleep(5)
                    else:
                        horn.write_text(counts + body + "(check-sat)\\n")
                    """))
            os.chmod(compiler, 0o755)
            trap = os.path.join(scratch, "golem-called")
            solver = os.path.join(scratch, "golem")
            with open(solver, "w", encoding="utf-8") as f:
                f.write(f"#!{sys.executable}\nopen({trap!r}, 'w').close()\n")
            os.chmod(solver, 0o755)

            programs = ["affine_tag", "avl_tree", "binary_plus", "binary_upper_bound",
                        "binomial_heap", "broader_guard", "liquid_bcopy"]

            def export(directory, check_timeout=None):
                out = os.path.join(scratch, directory)
                cmd = [
                    "--export-only", "--compiler", compiler, "--jobs", "2",
                    "--infer-timeout", "1",
                    "--solvers", "golem", "--out", out,
                ]
                if check_timeout is not None:
                    cmd += ["--check-timeout", check_timeout]
                proc = run_evaluate(cmd + programs, env=dict(os.environ, PATH=scratch))
                self.assertEqual(proc.returncode, 0, proc.stderr)
                self.assertEqual(os.listdir(out), ["export_only.csv"])
                return os.path.join(out, "export_only.csv")

            baseline = export("baseline")
            header, fields, records = evaluate.read_csv_with_header(baseline)
            meta = evaluate.parse_header_meta(header)
            self.assertEqual(meta["compiler_sha256"], evaluate.file_sha256(compiler))
            self.assertEqual(meta["invargent"], "unknown (supplied binary)")
            self.assertEqual(
                meta["limits"],
                "InvarGenT 1 s per program, checker -check_timeout 60000 (60 s)",
            )
            self.assertNotIn("golem", fields)
            self.assertNotIn("answer_solves", fields)
            self.assertEqual([r["program"] for r in records], programs)
            self.assertCountEqual([json.loads(line) for line in read_text(calls).splitlines()], [
                ["-no_verif", "-no_ml", "-horn", program + ".smt2",
                 "-check_timeout", "60000", program + ".gadt"]
                for program in programs
            ])
            for row in records:
                self.assertEqual(row["flags"], "")
                self.assertEqual(row["fixture_sha256"], evaluate.fixture_sha256(row["program"]))
            by_name = {r["program"]: r for r in records}
            for program, expected in (("affine_tag", "undecided"), ("avl_tree", ""),
                                      ("binary_plus", "refuted"), ("binomial_heap", "refuted")):
                self.assertEqual(by_name[program]["invargent"], "checker rejects", program)
                self.assertEqual(by_name[program]["checker_verdict"], expected, program)
            accepted = by_name["broader_guard"]
            timed_out = by_name["liquid_bcopy"]
            self.assertEqual(accepted["invargent"], "accepts")
            self.assertEqual(accepted["checker_verdict"], "accepted")
            self.assertEqual(accepted["horn_export"], "yes")
            counts = ("predicates", "rules", "queries", "existential", "quantified")
            self.assertEqual([accepted[key] for key in counts], ["1", "2", "3", "1", "0"])
            self.assertEqual(timed_out["invargent"], "timeout")
            self.assertEqual(timed_out["horn_export"], "")
            self.assertEqual(by_name["binary_upper_bound"]["invargent"], "accepts")
            self.assertEqual(by_name["binary_upper_bound"]["horn_export"], "missing")
            for row in records:
                if row is accepted:
                    continue
                self.assertTrue(all(row[key] == "" for key in counts), row)

            changed = run_compare(baseline, export("changed", "30000"))
            self.assertEqual(changed.returncode, 0, changed.stderr)
            self.assertIn(
                "Run limits changed: limits ("
                "'InvarGenT 1 s per program, checker -check_timeout 60000 (60 s)' -> "
                "'InvarGenT 1 s per program, checker -check_timeout 30000 (30 s)')",
                changed.stdout,
            )
            self.assertNotIn("input changed: flags", changed.stdout)
            self.assertNotIn("Only timings changed.", changed.stdout)

            same = run_compare(baseline, export("same", "60000"))
            self.assertEqual(same.returncode, 0, same.stderr)
            self.assertIn(f"Paired rows: {len(programs)}. Unpaired rows: 0.", same.stdout)
            self.assertRegex(same.stdout, r"Only timings changed\.|No row differences\.")
            self.assertFalse(os.path.exists(trap))

    def test_malformed_horn_export_is_tool_error(self):
        counts = (
            "; pre_f: description\n"
            "; Clauses: 2 rules, 3 queries.\n"
            "; Existential heads: 1.\n"
            "; Quantified bodies: 0.\n"
        )
        body = "(set-logic HORN)\n"
        bad_cases = [
            ("missing_check_sat", (counts + body).encode("utf-8"), "missing final (check-sat)"),
            ("header_after_body", (body + counts + "(check-sat)\n").encode("utf-8"),
             "header check failed"),
            ("duplicate_header", (counts + "; Existential heads: 1.\n" + body + "(check-sat)\n").encode("utf-8"),
             "header check failed"),
            ("malformed_plus_valid_header",
             ("; Clauses: unknown\n" + counts + body + "(check-sat)\n").encode("utf-8"),
             "header check failed"),
            ("invalid_utf8", b"\xff\xfe(check-sat)\n", "not valid UTF-8"),
        ]
        for label, payload, expected_err in bad_cases:
            with self.subTest(case=label), tempfile.TemporaryDirectory(dir=temp_parent()) as scratch:
                compiler = os.path.join(scratch, "supplied compiler")
                with open(compiler, "w", encoding="utf-8") as f:
                    f.write(f"#!{sys.executable}\nimport sys\nfrom pathlib import Path\n"
                            "argv = sys.argv[1:]\n"
                            "horn = Path(argv[argv.index('-horn') + 1])\n"
                            f"horn.write_bytes({payload!r})\n")
                os.chmod(compiler, 0o755)
                out = os.path.join(scratch, "results")
                proc = run_evaluate([
                    "--export-only", "--compiler", compiler, "--solvers", "",
                    "--out", out, "broader_guard",
                ])
                self.assertEqual(proc.returncode, 1, proc.stderr)
                self.assertIn("error: broader_guard: broader_guard.smt2:", proc.stderr)
                self.assertIn(expected_err, proc.stderr)
                self.assertFalse(os.path.exists(out))

    def test_malformed_horn_export_is_tool_error_after_timeout_or_nonzero_exit(self):
        # Even when the compiler times out or exits non-zero (e.g., a pre-atomic
        # binary killed mid-write), a malformed .smt2 on disk is a tool error.
        partial = (
            "; pre_f: description\n"
            "; Clauses: 2 rules, 3 queries.\n"
            "; Existential heads: 1.\n"
            "; Quantified bodies: 0.\n"
            "(set-logic HORN)\n"
        )
        for kind, trailer in (("timeout", "time.sleep(5)\n"), ("nonzero", "sys.exit(1)\n")):
            with self.subTest(kind=kind), tempfile.TemporaryDirectory(dir=temp_parent()) as scratch:
                compiler = os.path.join(scratch, "supplied compiler")
                with open(compiler, "w", encoding="utf-8") as f:
                    f.write(f"#!{sys.executable}\nimport sys, time\nfrom pathlib import Path\n"
                            "argv = sys.argv[1:]\n"
                            "horn = Path(argv[argv.index('-horn') + 1])\n"
                            f"horn.write_text({partial!r}, encoding='utf-8')\n"
                            + trailer)
                os.chmod(compiler, 0o755)
                out = os.path.join(scratch, "results")
                proc = run_evaluate([
                    "--export-only", "--compiler", compiler, "--infer-timeout", "1",
                    "--solvers", "", "--out", out, "broader_guard",
                ])
                self.assertEqual(proc.returncode, 1, proc.stderr)
                self.assertIn("error: broader_guard: broader_guard.smt2:", proc.stderr)
                self.assertIn("missing final (check-sat)", proc.stderr)
                self.assertFalse(os.path.exists(out))


class RoundTripTest(unittest.TestCase):
    """--round-trip on live programs, and its outcomes on a double of the compiler."""

    def test_live_programs(self):
        with tempfile.TemporaryDirectory(dir=temp_parent()) as scratch:
            # The sort takes about a second to infer and many times that to verify.
            proc = run_evaluate(["--round-trip", "--verify-timeout", "1", "--out", scratch,
                                 "broader_guard", "liquid_heapsort"])
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertIn("1 of 2 accepted programs verify", proc.stderr)
            self.assertEqual(os.listdir(scratch), ["round_trip.csv"])
            header, _, rows = evaluate.read_csv_with_header(Path(scratch, "round_trip.csv"))
            self.assertIn("programs: %d" % len(evaluate.load_programs()), header)
            self.assertIn("limits: InvarGenT 180 s per program, checker -check_timeout 60000 "
                          "(60 s), -verify 1 s per program", header)
            self.assertEqual(
                [(r["program"], r["invargent"], r["round_trip"], r["detail"]) for r in rows],
                [("broader_guard", "accepts", "verified", ""),
                 ("liquid_heapsort", "accepts", "timeout", "")])
            self.assertEqual(rows[0]["fixture_sha256"], evaluate.fixture_sha256("broader_guard"))

    def outcome(self, first, second, *, flags="", rewrite=False):
        """Run one row on a compiler whose two runs end as given."""
        self.commands = []

        def fake_run(cmd, timeout, cwd):
            self.commands.append(cmd)
            self.assertEqual(timeout, 360 if "-verify" in cmd else 180)
            if "-verify" not in cmd or rewrite:
                Path(cwd, "broader_guard.gadti").write_text(str(len(self.commands)))
            return (*(second if "-verify" in cmd else first), 1.0)

        args = types.SimpleNamespace(infer_timeout=180, verify_timeout=360, check_timeout=60000,
                                     keep=False)
        with mock.patch.object(evaluate, "run", side_effect=fake_run):
            return evaluate.round_trip(("broader_guard", "sprint", flags, "", ""), args)

    def test_failures(self):
        accepted = (0, "")
        for second, expected in (
            ((None, ""), "timeout"),
            ((-9, ""), "killed"),
            ((2, "File:\nContradiction in type: Type mismatch\ntypes involved:\n"), "contradiction"),
            ((2, "The interface p.gadti requires a more general type for f, and the inferred "
                 "type needs more:\n  0 <= n"), "less_general"),
            ((2, "The interface p.gadti could not be verified for f (budget):\n"),
             "contract_undecided"),
            ((2, "Checker: [undecided] 1 obligation fails:"), "undecided"),
            # A diagnostic quoted inside another line classifies nothing.
            ((2, "Note: No answer in type: Answers do not converge"), "other"),
        ):
            with self.subTest(expected=expected):
                row = self.outcome(accepted, second)
                self.assertEqual((row["invargent"], row["round_trip"]), ("accepts", expected))
                self.assertIn(expected, evaluate.ROUND_TRIP_FAILURES)

    def test_unaccepted_program_is_not_verified(self):
        for first, expected in (((2, "No answer in type: x"), "rejects"), ((None, ""), "timeout"),
                                ((2, "Checker: [refuted] 1 obligation fails:"), "checker rejects")):
            with self.subTest(expected=expected):
                row = self.outcome(first, (0, ""))
                self.assertEqual(row["invargent"], expected)
                self.assertNotIn("round_trip", row)
                self.assertEqual(len(self.commands), 1)

    def test_tool_errors(self):
        crash = (2, "Checker: z3 stopped responding")
        for row, message in (
            (self.outcome((0, ""), crash), "z3 stopped responding"),
            (self.outcome(crash, (0, "")), "z3 stopped responding"),
            (self.outcome((0, ""), (0, ""), rewrite=True), "changed the interface"),
            (self.outcome((0, ""), (0, ""), flags="-auto"), "-auto settings"),
        ):
            self.assertIn(message, row["tool_error"])
        with tempfile.TemporaryDirectory(dir=temp_parent()) as scratch, \
             mock.patch.object(evaluate.tempfile, "tempdir", scratch):
            row = evaluate.round_trip(("no_such_program", "sprint", "", "", ""),
                                      types.SimpleNamespace(keep=False))
            self.assertIn("no_such_program.gadt", row["tool_error"])
            self.assertEqual(os.listdir(scratch), [])

    def test_keep_leaves_the_interface_and_the_source(self):
        with tempfile.TemporaryDirectory(dir=temp_parent()) as scratch:
            for keep in ((), ("--keep",)):
                work = Path(scratch, "work" + "".join(keep))
                work.mkdir()
                proc = run_evaluate(["--round-trip", *keep, "--out", str(Path(scratch, "out")),
                                     "liquid_gauss_rowMax_2"], dict(os.environ, TMPDIR=str(work)))
                self.assertEqual(proc.returncode, 0, proc.stderr)
                self.assertEqual(
                    sorted(path.name for path in work.glob("invargent-round-trip-*/*")),
                    ["liquid_gauss_rowMax_2.gadt", "liquid_gauss_rowMax_2.gadti"] if keep else [])
                self.assertEqual(
                    re.findall(r"^Kept liquid_gauss_rowMax_2: (.*)$", proc.stderr, re.M),
                    [str(path) for path in work.iterdir()])

    def test_auto_row_verifies_under_the_winning_settings(self):
        args = types.SimpleNamespace(infer_timeout=180, verify_timeout=360, check_timeout=60000,
                                     keep=False)
        row = evaluate.round_trip(("non_pointwise_leq", "gadt", "-auto", "", ""), args)
        self.assertEqual((row.get("tool_error"), row["flags"], row["round_trip"]),
                         (None, "-auto", "verified"))
        self.outcome((0, "InvarGenT: Auto settings: -prefer_guess (attempt 5)\n"), (0, ""),
                     flags="-full_annot -auto")
        self.assertIn("-prefer_guess", self.commands[1])
        self.assertIn("-full_annot", self.commands[1])
        self.assertNotIn("-auto", self.commands[1])

    def test_refuses_another_mode(self):
        for mode in ("--export-only", "--reached-only", "--ablation", "--recheck",
                     "--entry-any-render", "--entry=any"):
            with self.subTest(mode=mode):
                proc = run_evaluate(["--round-trip", mode])
                self.assertEqual(proc.returncode, 2)
                self.assertIn("--round-trip cannot be combined", proc.stderr)

    def test_paper_names_every_class(self):
        self.assertEqual(set(gen_numbers.ROUND_TRIP_CLASSES) | {"killed", "other"},
                         set(evaluate.ROUND_TRIP_FAILURES))


class AblationCompilerTest(unittest.TestCase):
    def test_supplied_compiler_lists_and_runs_strategies(self):
        with tempfile.TemporaryDirectory(dir=temp_parent()) as scratch:
            compiler = Path(scratch, "supplied compiler")
            compiler.write_text("""#!/bin/sh
case "$*" in
    -list_strategies) echo 'cycle_external external strategy'; exit 0 ;;
    *'-disable all'*)
        echo 'Perhaps increase the -external_budget parameter.'
        echo 'Perhaps increase the -num_search_rows parameter.'
        exit 1 ;;
    *'-disable cycle_external'*) name=disabled ;;
    *'-no_cycles'*) name=acyclic ;;
    *) name=default ;;
esac
echo 'Strategies reached: cycle_external'
echo "val $name : Int" > broader_guard.gadti
""", encoding="utf-8")
            compiler.chmod(0o755)
            dune = Path(scratch, "dune")
            dune.write_text("#!/bin/sh\nexit 1\n", encoding="utf-8")
            dune.chmod(0o755)
            env = dict(os.environ, PATH=scratch + os.pathsep + os.environ["PATH"])
            for mode, csv_name in (
                ("--reached-only", "reached.csv"),
                ("--ablation-single-pass", "ablation_single_pass.csv"),
            ):
                with self.subTest(mode=mode):
                    out = Path(scratch, mode)
                    proc = run_evaluate([
                        mode, "--compiler", os.path.relpath(compiler, ROOT),
                        "--jobs", "2", "--out", str(out), "broader_guard",
                    ], env)
                    self.assertEqual(proc.returncode, 0, proc.stderr)
                    header, _, rows = evaluate.read_csv_with_header(out / csv_name)
                    meta = evaluate.parse_header_meta(header)
                    self.assertEqual(meta["compiler_sha256"], evaluate.file_sha256(compiler))
                    self.assertEqual(meta["invargent"], "unknown (supplied binary)")
                    self.assertEqual(meta["ocaml"], "unknown (supplied binary)")
                    self.assertEqual(meta["strategies"], "cycle_external")
                    self.assertEqual(rows[0]["signature_sha256"],
                                     evaluate.signature_sha256("val default : Int"))
                    if mode == "--reached-only":
                        self.assertEqual([r["reached"] for r in rows], ["cycle_external"])
                    else:
                        self.assertEqual([r["strategy"] for r in rows],
                                         ["none", "cycle_external", "no_cycles", "all"])
                        self.assertEqual(rows[1]["signature_sha256"],
                                         evaluate.signature_sha256("val disabled : Int"))
                        self.assertEqual(rows[2]["signature_sha256"],
                                         evaluate.signature_sha256("val acyclic : Int"))
                        self.assertEqual(rows[3]["outcome"], "rejects")
                        self.assertEqual(rows[3]["budget_hints"], "-num_search_rows")

    def test_keep_prints_the_directory_of_each_run(self):
        with tempfile.TemporaryDirectory(dir=temp_parent()) as scratch:
            compiler = Path(scratch, "compiler")
            compiler.write_text("""#!/bin/sh
[ "$*" != -list_strategies ] || { echo 'cycle_external external strategy'; exit 0; }
echo 'Strategies reached: cycle_external'
echo 'val x : Int' > broader_guard.gadti
""", encoding="utf-8")
            compiler.chmod(0o755)

            def run(mode, *keep):
                """Return stderr, the table without its times, and the directories left."""
                work = Path(scratch, "work" + mode + "".join(keep))
                work.mkdir()
                out = Path(scratch, "out" + mode + "".join(keep))
                proc = run_evaluate([mode, *keep, "--compiler", str(compiler), "--jobs", "2",
                                     "--out", str(out), "broader_guard"],
                                    dict(os.environ, TMPDIR=str(work)))
                self.assertEqual(proc.returncode, 0, proc.stderr)
                table, = out.iterdir()
                header, columns, rows = evaluate.read_csv_with_header(table)
                header = [line for line in header
                          if not line.startswith(("date:", "load average"))]
                rows = [{k: v for k, v in row.items() if not k.endswith("time")} for row in rows]
                return proc.stderr, (header, columns, rows), set(
                    map(str, work.glob("invargent-ablation-*")))

            default = ["broader_guard"]
            for mode, labels in (
                ("--reached-only", default),
                ("--ablation-single-pass", default + [
                    "broader_guard -disable all", "broader_guard -disable cycle_external",
                    "broader_guard -no_cycles"]),
            ):
                with self.subTest(mode=mode):
                    stderr, plain, left = run(mode)
                    self.assertNotIn("Kept", stderr)
                    self.assertEqual(left, set())
                    stderr, kept, left = run(mode, "--keep")
                    self.assertEqual(kept, plain)
                    printed = re.findall(r"^Kept (.*): (/.*)$", stderr, re.M)
                    self.assertEqual(sorted(label for label, _ in printed), labels)
                    self.assertEqual({path for _, path in printed}, left)
                    self.assertEqual(len(left), len(labels))
                    for path in left:
                        self.assertEqual(sorted(os.listdir(path)),
                                         ["broader_guard.gadt", "broader_guard.gadti"])

    def test_unsupported_no_cycles_is_not_an_inference_rejection(self):
        with tempfile.TemporaryDirectory(dir=temp_parent()) as scratch:
            compiler = Path(scratch, "old-compiler")
            compiler.write_text("""#!/bin/sh
case "$*" in
    -list_strategies) echo 'external strategy'; exit 0 ;;
    *-no_cycles*)
        echo "invargent: unknown option '-no_cycles'." >&2
        exit 2 ;;
esac
echo 'Strategies reached: external'
echo 'val x : Int' > fixed_orbit.gadti
""", encoding="utf-8")
            compiler.chmod(0o755)
            out = Path(scratch, "out")
            proc = run_evaluate([
                "--ablation-single-pass", "--compiler", str(compiler),
                "--jobs", "2", "--out", str(out), "fixed_orbit",
            ])
            self.assertEqual(proc.returncode, 1, proc.stderr)
            self.assertIn("error: fixed_orbit: invargent: unknown option '-no_cycles'.",
                          proc.stderr)
            self.assertFalse((out / "ablation_single_pass.csv").exists())

    def test_option_error_cancels_queued_cells(self):
        failed = concurrent.futures.Future()
        failed.set_exception(evaluate.ToolError("unsupported flag"))
        queued = concurrent.futures.Future()
        pool = mock.Mock()
        pool.submit.side_effect = [failed, queued]
        row = ("fixed_orbit", "sprint", "-full_annot", "cyclic", "")
        jobs = {s: (row, [s]) for s in ("no_cycles", "all")}
        with self.assertRaisesRegex(evaluate.ToolError, "unsupported flag"):
            evaluate.run_ablation_jobs(pool, jobs, None, {"fixed_orbit": b""})
        self.assertTrue(queued.cancelled())

    def test_failed_strategy_listing_reports_compiler_error(self):
        with tempfile.TemporaryDirectory(dir=temp_parent()) as scratch:
            compiler = Path(scratch, "old-compiler")
            compiler.write_text("#!/bin/sh\necho 'unsupported option' >&2\nexit 2\n",
                                encoding="utf-8")
            compiler.chmod(0o755)
            out = Path(scratch, "out")
            proc = run_evaluate([
                "--reached-only", "--compiler", str(compiler),
                "--out", str(out), "broader_guard",
            ])
            self.assertEqual(proc.returncode, 1, proc.stderr)
            self.assertIn("error: " + os.path.realpath(compiler)
                          + " -list_strategies: unsupported option", proc.stderr)
            self.assertNotIn("Traceback", proc.stderr)
            self.assertFalse((out / "reached.csv").exists())

    @staticmethod
    def write_stalled_lister(scratch):
        """Write a compiler that prints a partial strategy listing and stalls."""
        compiler = Path(scratch, "stalled compiler")
        compiler.write_text("""#!/bin/sh
[ "$*" = "-list_strategies" ] || exit 2
echo 'partial incomplete listing'
exec sleep 2
""", encoding="utf-8")
        compiler.chmod(0o755)
        return compiler

    def test_stalled_required_strategy_lookup_reports_timeout(self):
        with tempfile.TemporaryDirectory(dir=temp_parent()) as scratch:
            compiler = self.write_stalled_lister(scratch)
            with mock.patch.object(evaluate, "STRATEGY_LIST_TIMEOUT_S", 0.1), \
                 self.assertRaises(evaluate.ToolError) as cm:
                evaluate.strategies(str(compiler))
            self.assertEqual(str(cm.exception),
                             f"{compiler} -list_strategies: timed out after 0.1 s")

    def test_stalled_optional_listing_renders_the_csv_strategies(self):
        with tempfile.TemporaryDirectory(dir=temp_parent()) as scratch:
            compiler = self.write_stalled_lister(scratch)
            Path(scratch, "ablation.csv").write_text(
                "program,tier,strategy,outcome,time,detail\n"
                "p,sprint,none,accepts,0.10,reached: partial\n"
                "p,sprint,partial,rejects,0.10,\n", encoding="utf-8")
            with mock.patch.object(evaluate, "EXE", str(compiler)), \
                 mock.patch.object(evaluate, "STRATEGY_LIST_TIMEOUT_S", 0.1):
                evaluate.render_ablation(scratch, ["strategies: partial"])
            report = Path(scratch, "ablation.md").read_text(encoding="utf-8")
            self.assertNotIn("incomplete listing", report)
            self.assertIn("| partial |  | 1 | 1 | p (rejects) |", report)

    def test_retrying_modes_require_checkout_compiler(self):
        for mode in ("--ablation", "--ablation-full", "--recheck"):
            with self.subTest(mode=mode), tempfile.TemporaryDirectory(dir=temp_parent()) as out:
                proc = run_evaluate([mode, "--compiler", sys.executable, "--out", out])
                self.assertEqual(proc.returncode, 2, proc.stderr)
                self.assertIn("--compiler requires", proc.stderr)
                self.assertEqual(os.listdir(out), [])


class ExpectedTypeTest(unittest.TestCase):
    @staticmethod
    def _target(name):
        return evaluate.read_text(os.path.join(evaluate.EXAMPLES, name + ".gadti.target"))

    def _verdicts(self, name, printed, target=None):
        """Return the expected-type verdicts of evaluate.py and parity_tally.py.

        A given target replaces the committed one for both consumers.
        """
        examples = evaluate.EXAMPLES
        tmp = None
        if target is None:
            target = self._target(name)
        else:
            tmp = tempfile.mkdtemp(prefix="invargent-target-", dir=temp_parent())
            self.addCleanup(shutil.rmtree, tmp)
            shutil.copy(os.path.join(examples, name + ".gadt"), tmp)
            with open(os.path.join(tmp, name + ".gadti.target"), "w", encoding="utf-8") as f:
                f.write(target)
            examples = tmp

        evaluated = self._evaluate_printed(name, printed, examples)
        return evaluated, parity_tally.classify_run(0, "", printed, [], target)["target_match"]

    @staticmethod
    def _evaluate_printed(name, printed, examples):
        def fake_run(cmd, timeout, cwd):
            with open(os.path.join(cwd, name + ".gadti"), "w", encoding="utf-8") as f:
                f.write(printed)
            return 0, CHECKER_SUMMARY, 0.0

        row = (name, "sprint", "", "", "")
        args = types.SimpleNamespace(
            compiler=None, export_only=False, infer_timeout=180, check_timeout=60000,
            entry="inferred", keep=False,
        )
        with mock.patch.object(evaluate, "run", side_effect=fake_run), \
             mock.patch.object(evaluate, "EXAMPLES", examples):
            return evaluate.evaluate(row, args, [])["expected_type"]

    def test_annotated_references(self):
        for name in ("liquid_simplex_step_3", "non_pointwise_fd_comp_harder"):
            with self.subTest(name=name):
                target = self._target(name + "_annotated")
                self.assertFalse(os.path.exists(
                    os.path.join(evaluate.EXAMPLES, name + ".gadti.target")))
                self.assertEqual(self._evaluate_printed(name, target, evaluate.EXAMPLES), "yes")
                self.assertEqual(
                    self._evaluate_printed(name, target + "\nval extra : Int", evaluate.EXAMPLES),
                    "no",
                )
                with tempfile.TemporaryDirectory(dir=temp_parent()) as examples:
                    shutil.copy(os.path.join(evaluate.EXAMPLES, name + ".gadt"), examples)
                    with self.assertRaisesRegex(
                        FileNotFoundError, name + r"_annotated\.gadti\.target"
                    ):
                        self._evaluate_printed(name, target, examples)

    def test_wrapped_target_matches(self):
        name = "moving_floor"
        target = self._target(name)
        wrap = "].\n   Integer"
        self.assertIn(wrap, target)
        printed = target.replace(wrap, "].Integer", 1)
        self.assertEqual(self._verdicts(name, printed), ("yes", "yes"))

    def test_ascii_and_unicode_spellings_match(self):
        name = "moving_floor"
        unicode = self._target(name)
        ascii = unicode
        for spelling, ascii_spelling in [("⟶", "-->"), ("→", "->"), ("∀", "all "), ("∃", "ex "),
                                         ("≤", "<="), ("∧", "&&")]:
            self.assertIn(spelling, unicode)
            ascii = ascii.replace(spelling, ascii_spelling)
        changed = ascii.replace("Integer m ->", "Integer m -->", 1)
        self.assertNotEqual(changed, ascii)
        # Each side may carry the ASCII spelling. ARROW and LONGARROW stay apart in either.
        for label, printed, target, changed_printed, changed_target in [
            ("ASCII signature", ascii, None, changed, None),
            ("ASCII target", unicode, ascii, unicode, changed),
        ]:
            with self.subTest(label):
                self.assertEqual(self._verdicts(name, printed, target), ("yes", "yes"))
                self.assertEqual(self._verdicts(name, changed_printed, changed_target),
                                 ("no", "no"))

    def test_lexer_aliases(self):
        for left, right in [
            ("∀n. Num n → Num n", "all n. Num n -> Num n"),
            ("∃k[k ≤ n ∧ 0 ≤ k]", "exists k[k <= n && 0 <= k]"),
            ("∃k", "\\E k"),
            ("Eff ⊥ ⊔ ⊤ ⊓ e", "Eff \\bot \\/ top /\\ e"),
            ("a ⟹ b ⟶ c", "a ==> b --> c"),
        ]:
            with self.subTest(left=left, right=right):
                self.assertEqual(evaluate.signature_tokens(left),
                                 evaluate.signature_tokens(right))
        for left, right in [
            ("A → B", "A ⟶ B"),
            ("A -> B", "A ==> B"),
            ("∀n. A n", "ex n. A n"),
            ("x && y", "x and y"),
            ("toplevel", "⊤"),
            # The benchmark compares doc comment and string payloads verbatim.
            ("(** A -> B *)", "(** A → B *)"),
            ('"->"', '"→"'),
        ]:
            with self.subTest(left=left, right=right):
                self.assertNotEqual(evaluate.signature_tokens(left),
                                    evaluate.signature_tokens(right))

    def test_aliases_follow_lexer(self):
        """LEXER_ALIASES joins exactly the spellings Lexer.token reads as one token."""
        with open(os.path.join(ROOT, "src", "Lexer.mll"), encoding="utf-8") as f:
            rules = f.read().split("rule token = parse", 1)[1].split("\nand comment", 1)[0]
        spellings = collections.defaultdict(set)
        # A rule's literal is a string ("->") or a character ('*').
        rule = r"""^\s*\|\s*(?:"((?:[^"\\]|\\.)*)"|'([^'\\]|\\.)')\s*\{\s*([A-Z_]+)\s*\}"""
        for string, char, token in re.findall(rule, rules, re.M):
            spellings[token].add(re.sub(r"\\(.)", r"\1", string or char))
        self.assertIn("*", spellings["STAR"])
        self.assertIn("→", spellings["ARROW"])
        aliased = set()
        token_of = {}
        for token, group in spellings.items():
            with self.subTest(token=token):
                for spelling in group:
                    self.assertEqual(evaluate.SIGNATURE_TOKEN.findall(spelling), [spelling])
                canonical = {evaluate.LEXER_ALIASES.get(t, t) for t in group}
                self.assertEqual(len(canonical), 1)
                # Different lexer tokens must not share a spelling after aliasing.
                self.assertEqual(token_of.setdefault(canonical.pop(), token), token)
            if len(group) > 1:
                aliased |= group
        canonical = set(evaluate.LEXER_ALIASES.values())
        self.assertEqual(set(evaluate.LEXER_ALIASES) | canonical, aliased)

    def test_token_boundaries_and_payloads(self):
        for left, right in [
            ("Integer n", "Integern"),
            ("Integer -1", "Integer - 1"),
            ("A -> B", "A - > B"),
            ('"external  name"', '"external name"'),
            ("(** alpha  beta *)", "(** alpha beta *)"),
            ("(** alpha\r\nbeta *)", "(** alpha\nbeta *)"),
            ("val f : Int (*) note *)", "val f : Int"),
        ]:
            with self.subTest(left=left, right=right):
                self.assertNotEqual(evaluate.signature_tokens(left),
                                    evaluate.signature_tokens(right))
        self.assertEqual(evaluate.signature_tokens("Integer(* nested (* note *) *)n"),
                         evaluate.signature_tokens("Integer n"))


class EvaluateSmokeTest(unittest.TestCase):
    def test_quantified_query_counts(self):
        for name, total, quantified in (("affine_quarters", 20, 5),
                                        ("folded_cyclic_value", 5, 0)):
            with self.subTest(name=name), tempfile.TemporaryDirectory(dir=temp_parent()) as work:
                filename = name + ".gadt"
                Path(work, filename).write_bytes(evaluate.read_fixture(name)[0])
                cmd = evaluate.checked_invargent_cmd(
                    evaluate.EXE, ["-time", "-no_sig"], [], filename, None)
                proc = subprocess.run(["timeout", "-k", "5", "600", *cmd], cwd=work,
                                      capture_output=True, text=True)
                self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
                self.assertIn(f"{total} solver queries ({quantified} quantified),", proc.stdout)
                summary = evaluate.checker_timing(proc.stdout)
                self.assertEqual(summary.group("queries", "quantified"),
                                 (str(total), str(quantified)))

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
            header, _, csv_rows = evaluate.read_csv_with_header(
                os.path.join(out, "results.csv")
            )
            meta = evaluate.parse_header_meta(header)
            for key in ("invargent", "compiler_sha256", "z3", "box", "machine", "limits"):
                self.assertTrue(meta.get(key), f"missing {key} in results.csv header")
            self.assertEqual(meta["invargent"], unbuilt_revision())
            self.assertEqual(meta["compiler_sha256"], evaluate.file_sha256(evaluate.EXE))
            expected_limits = (
                "InvarGenT 180 s per program, checker -check_timeout 60000 (60 s), "
                "Horn answer and model checks 900 s per run, "
                "each CHC solver 60 s"
            )
            self.assertEqual(meta["limits"], expected_limits)
            rows = {r["program"]: r for r in csv_rows}
            self.assertEqual(set(rows), set(SMOKE_PROGRAMS))
            for prog in SMOKE_PROGRAMS:
                self.assertEqual(rows[prog]["invargent"], "accepts", prog)
                self.assertRegex(rows[prog]["checker_time"], r"^[0-9]+\.[0-9]{3}$")
                self.assertGreater(int(rows[prog]["obligations"]), 0)
                self.assertEqual(rows[prog]["spacer"], "sat", prog)
                self.assertEqual(rows[prog]["spacer_model"], "passes", prog)
                self.assertEqual(rows[prog]["flags"], "", prog)
                self.assertGreaterEqual(float(rows[prog]["answer_solves_time"]), 0)
                self.assertGreaterEqual(float(rows[prog]["answer_solves_int_time"]), 0)
                self.assertEqual(
                    rows[prog]["fixture_sha256"],
                    evaluate.fixture_sha256(prog),
                    prog,
                )
            md = read_text(os.path.join(out, "results.md"))
            tc = read_text(os.path.join(out, "toolchain.txt"))
            for key in ("invargent:", "compiler_sha256:", "z3:", "box:", "limits:"):
                self.assertIn(key, md)
                self.assertIn(key, tc)
            self.assertIn("- limits: " + expected_limits, md)
            self.assertIn("limits: " + expected_limits, tc.splitlines())
            for skipped in ("eldarica", "golem"):
                status = "not run" if shutil.which(evaluate.SOLVERS[skipped]["exe"]) else "not installed"
                line = f"{skipped}: {status}"
                self.assertIn(line, header)
                self.assertIn("- " + line, md)
                self.assertIn(line, tc.splitlines())
            for prog in SMOKE_PROGRAMS:
                self.assertIn(prog, md)

    def test_empty_solvers_flag_runs_invargent_alone(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-smoke-empty-solvers-", dir=temp_parent()
        ) as out:
            proc = run_evaluate([
                "--no-build", "--jobs", "1",
                "--solvers", "",
                "--out", out,
                "broader_guard",
            ])
            self.assertEqual(proc.returncode, 0, proc.stderr)
            header, fields, csv_rows = evaluate.read_csv_with_header(
                os.path.join(out, "results.csv")
            )
            self.assertEqual([r["program"] for r in csv_rows], ["broader_guard"])
            self.assertEqual(csv_rows[0]["invargent"], "accepts")
            for solver in evaluate.SOLVERS:
                self.assertNotIn(solver, fields)
                status = (
                    "not run" if shutil.which(evaluate.SOLVERS[solver]["exe"])
                    else "not installed"
                )
                self.assertIn(f"{solver}: {status}", header)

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
            header, _, rows = evaluate.read_csv_with_header(csv_path)
            meta = evaluate.parse_header_meta(header)
            for key in (
                "invargent", "compiler_sha256", "z3", "box", "machine",
                "strategies", "ablation_flags", "limit",
            ):
                self.assertTrue(meta.get(key), f"missing {key} in ablation.csv header")
            by_key = {(r["program"], r["strategy"]): r for r in rows}
            self.assertEqual(by_key[("broader_guard", "none")]["outcome"], "accepts")
            self.assertEqual(by_key[("broader_guard", "combined_guards")]["outcome"], "rejects")
            self.assertEqual(by_key[("liquid_bcopy", "none")]["outcome"], "accepts")
            self.assertEqual(by_key[("liquid_bcopy", "all")]["outcome"], "same")
            for r in rows:
                self.assertEqual(
                    r["fixture_sha256"], evaluate.fixture_sha256(r["program"])
                )
            first_md = read_text(md_path)
            self.assertIn("broader_guard", first_md)
            os.unlink(md_path)
            render = run_evaluate(["--no-build", "--ablation-render", "--out", out])
            self.assertEqual(render.returncode, 0, render.stderr)
            self.assertEqual(read_text(md_path), first_md)

    def test_two_rechecks_keep_initial_instability_in_paper(self):
        # The initial run and its automatic retry disagree. Both serial
        # rechecks then time out on the same cell.
        # The other program first gets an "all" cell when its default recovers.
        verdicts = {
            ("broader_guard", "all"): iter(["timeout", "rejects", "timeout", "timeout"]),
            ("liquid_bcopy", "none"): iter(["timeout", "accepts", "accepts"]),
            ("liquid_bcopy", "all"): iter(["timeout", "rejects"]),
        }

        def infer(row, args, disable, source_bytes):
            key = (row[0], disable[0] if disable else "none")
            return {
                "verdict": next(verdicts[key]) if key in verdicts else "accepts",
                "time": 1.0, "signature": None, "reached": [],
                "detail": "", "budget_hints": [],
            }

        with tempfile.TemporaryDirectory(dir=temp_parent()) as out, mock.patch.object(
            evaluate, "infer_alone", side_effect=infer
        ), contextlib.redirect_stderr(io.StringIO()):
            args = types.SimpleNamespace(
                out=out, jobs=1, infer_timeout=180, ablation_full=False, compiler=None)
            # The paper's generator also wants the ablation's flags for each -auto row.
            programs = evaluate.one_search([
                r for r in evaluate.load_programs()
                if r[0] in SMOKE_PROGRAMS or "-auto" in r[2].split()])
            evaluate.ablation(programs, args, evaluate.toolchain())
            path = Path(out, "ablation.csv")
            for recovered, new_cells in (("timeout", 1), ("rejects", 0)):
                evaluate.recheck_timeouts(args)
                header, _, rows = evaluate.read_csv_with_header(path)
                self.assertIn(f"(timeout reruns=2, new cells={new_cells})", header[-1])
                cells = {r["program"]: r for r in rows if r["strategy"] == "all"}
                cell = cells["broader_guard"]
                self.assertEqual(cell["first_outcome"], "unstable (timeout, then rejects)")
                self.assertEqual(cell["outcome"], "timeout")
                self.assertEqual(cells["liquid_bcopy"]["first_outcome"], "not run")
                self.assertEqual(cells["liquid_bcopy"]["outcome"], recovered)
            self.assertEqual(list(verdicts["broader_guard", "all"]), [])
            self.assertIn(
                "rejects, not run in the initial ablation", read_text(Path(out, "ablation.md"))
            )

            proc, paper = run_gen_numbers_on_results(out, ablation_bytes=path.read_bytes())
            self.assertEqual(proc.returncode, 0, proc.stderr)
            macros = _parse_tex_macros(read_text(paper / "numbers.tex"))
            self.assertEqual(macros["AblationRecheckPasses"], "2")
            self.assertEqual(macros["AblationInitialUnstableCells"], "1")
            self.assertEqual(macros["AblationUnstableCells"], "0")
            self.assertEqual(macros["AblationInitialTimeoutCells"], "0")
            self.assertIn("1 (0 after serial rechecking)", macros["AblationUnstableSummary"])
            self.assertEqual(evaluate.PRESERVING_RECHECK, gen_numbers.PRESERVING_RECHECK)
            self.assertEqual(evaluate.ABLATION_RECHECK_RE, gen_numbers.ABLATION_RECHECK_RE)

    def test_ablation_recheck_positive_and_negative_controls(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-smoke-recheck-", dir=temp_parent()
        ) as out:
            proc = run_evaluate([
                "--no-build", "--ablation", "--jobs", "2",
                "--out", out,
            ] + SMOKE_PROGRAMS)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            csv_path = os.path.join(out, "ablation.csv")
            md_path = os.path.join(out, "ablation.md")

            def rewrite_csv(target_dir, mutate_header=None, mutate_rows=None, source=csv_path):
                hdr, fnames, recs = evaluate.read_csv_with_header(source)
                hdr = list(hdr)
                recs = [dict(r) for r in recs]
                if mutate_header:
                    hdr = mutate_header(hdr)
                if mutate_rows:
                    recs = mutate_rows(recs)
                out_csv = os.path.join(target_dir, "ablation.csv")
                with open(out_csv, "w", newline="") as f:
                    for l in hdr:
                        f.write("# " + l + "\n")
                    w = csv.DictWriter(f, fieldnames=fnames, extrasaction="ignore")
                    w.writeheader()
                    for r in recs:
                        w.writerow(r)
                shutil.copy(md_path, os.path.join(target_dir, "ablation.md"))
                return out_csv, os.path.join(target_dir, "ablation.md")

            def mark_timeout(recs):
                for r in recs:
                    if r["program"] == "broader_guard" and r["strategy"] == "combined_guards":
                        r["outcome"] = "timeout"
                return recs

            # Positive control: valid provenance, one timed-out strategy cell.
            _, _, orig_rows = evaluate.read_csv_with_header(csv_path)
            orig_none_time = next(
                r["time"] for r in orig_rows
                if r["program"] == "broader_guard" and r["strategy"] == "none"
            )
            pos_dir = os.path.join(out, "pos")
            os.makedirs(pos_dir)
            pos_csv, pos_md = rewrite_csv(pos_dir, mutate_rows=mark_timeout)
            recheck = run_evaluate(["--no-build", "--recheck", "--out", pos_dir])
            self.assertEqual(recheck.returncode, 0, recheck.stderr)
            pos_hdr, _, pos_rows = evaluate.read_csv_with_header(pos_csv)
            by_key = {(r["program"], r["strategy"]): r for r in pos_rows}
            cell = by_key[("broader_guard", "combined_guards")]
            self.assertEqual(cell["first_outcome"], "timeout")
            self.assertEqual(cell["outcome"], "rejects")
            self.assertEqual(
                cell["fixture_sha256"], evaluate.fixture_sha256("broader_guard")
            )
            self.assertEqual(by_key[("broader_guard", "none")]["time"], orig_none_time)
            for r in pos_rows:
                if r["program"] == "broader_guard":
                    self.assertEqual(r["baseline_time"], orig_none_time, r["strategy"])
            self.assertTrue(any(l.startswith("recheck (`--recheck`):") for l in pos_hdr))
            md_after = read_text(pos_md)
            render = run_evaluate(["--no-build", "--ablation-render", "--out", pos_dir])
            self.assertEqual(render.returncode, 0, render.stderr)
            self.assertEqual(read_text(pos_md), md_after)

            # Positive control: timed-out default recovers and inserts strategy rows
            # with flags and fixture_sha256 so a second --recheck also passes.
            rec_dir = os.path.join(out, "recover")
            os.makedirs(rec_dir)

            def drop_to_timeout_default(recs):
                kept = []
                for r in recs:
                    if r["program"] == "broader_guard":
                        if r["strategy"] == "none":
                            r["outcome"] = "timeout"
                            r["time"] = "180.00"
                            r["baseline"] = "timeout"
                            r["baseline_time"] = "180.00"
                            r["detail"] = "reached: unknown"
                            kept.append(r)
                    else:
                        kept.append(r)
                return kept

            rec_csv, _ = rewrite_csv(rec_dir, mutate_rows=drop_to_timeout_default)
            recheck_rec = run_evaluate(["--no-build", "--recheck", "--out", rec_dir])
            self.assertEqual(recheck_rec.returncode, 0, recheck_rec.stderr)
            _, _, rec_rows = evaluate.read_csv_with_header(rec_csv)
            broader_rows = [r for r in rec_rows if r["program"] == "broader_guard"]
            none_row = next(r for r in broader_rows if r["strategy"] == "none")
            self.assertNotEqual(none_row["time"], "180.00")
            for r in broader_rows:
                self.assertEqual(r["baseline_time"], none_row["time"], r["strategy"])
            inserted = [r for r in broader_rows if r["strategy"] != "none"]
            self.assertTrue(inserted)
            for r in inserted:
                self.assertEqual(r["first_outcome"], "not run")
                self.assertEqual(
                    r["fixture_sha256"], evaluate.fixture_sha256("broader_guard")
                )
            recheck_again = run_evaluate(["--no-build", "--recheck", "--out", rec_dir])
            self.assertEqual(recheck_again.returncode, 0, recheck_again.stderr)

            # Positive control: if strategy rows already exist beside a timed-out
            # default, recovering `none` updates baseline_time on every row too.
            rec_existing_dir = os.path.join(out, "recover_existing")
            os.makedirs(rec_existing_dir)

            def timeout_default_with_existing_rows(recs):
                for r in recs:
                    if r["program"] == "broader_guard":
                        r["baseline"] = "timeout"
                        r["baseline_time"] = "180.00"
                        if r["strategy"] == "none":
                            r["outcome"] = "timeout"
                            r["time"] = "180.00"
                            r["detail"] = "reached: unknown"
                return recs

            rec_ex_csv, _ = rewrite_csv(
                rec_existing_dir, mutate_rows=timeout_default_with_existing_rows
            )
            recheck_ex = run_evaluate(["--no-build", "--recheck", "--out", rec_existing_dir])
            self.assertEqual(recheck_ex.returncode, 0, recheck_ex.stderr)
            _, _, rec_ex_rows = evaluate.read_csv_with_header(rec_ex_csv)
            broader_ex = [r for r in rec_ex_rows if r["program"] == "broader_guard"]
            none_ex = next(r for r in broader_ex if r["strategy"] == "none")
            self.assertNotEqual(none_ex["time"], "180.00")
            self.assertGreater(len(broader_ex), 1)
            for r in broader_ex:
                self.assertEqual(r["baseline_time"], none_ex["time"], r["strategy"])

            # Negative controls: each must fail closed BEFORE any write.
            def assert_refused(label, expected_msg, mutate_header=None, mutate_rows=None,
                               source=csv_path):
                neg_dir = os.path.join(out, "neg_" + label)
                os.makedirs(neg_dir)
                neg_csv, neg_md = rewrite_csv(
                    neg_dir, mutate_header=mutate_header, mutate_rows=mutate_rows, source=source
                )
                csv_before = read_text(neg_csv)
                md_before = read_text(neg_md)
                res = run_evaluate(["--no-build", "--recheck", "--out", neg_dir])
                self.assertNotEqual(res.returncode, 0, f"{label} should have failed")
                self.assertIn(expected_msg, res.stderr, label)
                self.assertEqual(read_text(neg_csv), csv_before, f"{label} modified csv")
                self.assertEqual(read_text(neg_md), md_before, f"{label} modified md")

            mismatch = "'# recheck' header and 'first_outcome' column must occur together"
            assert_refused("lost_column", mismatch, mutate_header=lambda _: pos_hdr)
            assert_refused("lost_header", mismatch, source=pos_csv,
                           mutate_header=lambda h: [l for l in h if not l.startswith("recheck ")])
            legacy = "recheck (`--recheck`): 1 cell rerun"
            assert_refused(
                "lost_history", "may have overwritten first_outcome", source=pos_csv,
                mutate_header=lambda h: [legacy, legacy] + h,
            )

            def change_flag(recs):
                recs = mark_timeout(recs)
                for r in recs:
                    if r["program"] == "broader_guard":
                        r["flags"] = "-iterations_timeout 99"
                return recs

            assert_refused("changed_flag", "flags mismatch for 'broader_guard'",
                           mutate_rows=change_flag)

            def change_hash(recs):
                recs = mark_timeout(recs)
                for r in recs:
                    if r["program"] == "liquid_bcopy":
                        r["fixture_sha256"] = "0" * 64
                return recs

            assert_refused("changed_hash", "fixture_sha256 mismatch for 'liquid_bcopy'",
                           mutate_rows=change_hash)

            def change_tags(recs):
                recs = mark_timeout(recs)
                for r in recs:
                    if r["program"] == "liquid_bcopy":
                        r["tags"] = "cyclic"
                return recs

            assert_refused("changed_tags", "tags mismatch for 'liquid_bcopy'",
                           mutate_rows=change_tags)

            assert_refused(
                "bad_ablation_mode",
                "unrecognized ablation_mode header",
                mutate_header=lambda h: [
                    "ablation_mode: bogus" if l.startswith("ablation_mode: ") else l
                    for l in h
                ],
                mutate_rows=mark_timeout,
            )

            assert_refused(
                "changed_rev",
                "compiler revision mismatch",
                mutate_header=lambda h: [
                    "invargent: " + "0" * 40 if l.startswith("invargent: ") else l
                    for l in h
                ],
                mutate_rows=mark_timeout,
            )

            assert_refused(
                "changed_bin",
                "compiler_sha256 mismatch",
                mutate_header=lambda h: [
                    "compiler_sha256: " + "f" * 64
                    if l.startswith("compiler_sha256: ") else l
                    for l in h
                ],
                mutate_rows=mark_timeout,
            )

            # The scripts built with the dev profile before they recorded one.
            assert_refused(
                "no_profile",
                "missing provenance header keys: profile",
                mutate_header=lambda h: [l for l in h if not l.startswith("profile: ")],
                mutate_rows=mark_timeout,
            )

            assert_refused(
                "dev_profile",
                "profile mismatch: recorded 'dev', a recheck runs a release build",
                mutate_header=lambda h: [
                    "profile: dev" if l.startswith("profile: ") else l for l in h
                ],
                mutate_rows=mark_timeout,
            )

            assert_refused(
                "changed_box",
                "box mismatch",
                mutate_header=lambda h: [
                    "box: other-machine" if l.startswith("box: ") else l
                    for l in h
                ],
                mutate_rows=mark_timeout,
            )

            # Same box with a trailing `.local` suffix still passes --recheck.
            local_dir = os.path.join(out, "pos_dot_local")
            os.makedirs(local_dir)
            local_box = evaluate.normalize_box(evaluate.current_box()) + ".local"
            local_csv, _ = rewrite_csv(
                local_dir,
                mutate_header=lambda h: [
                    "box: " + local_box if l.startswith("box: ") else l
                    for l in h
                ],
                mutate_rows=mark_timeout,
            )
            recheck_local = run_evaluate(["--no-build", "--recheck", "--out", local_dir])
            self.assertEqual(recheck_local.returncode, 0, recheck_local.stderr)
            local_hdr, _, _ = evaluate.read_csv_with_header(local_csv)
            self.assertTrue(any(
                l.startswith("recheck (`--recheck`):") and "(box " in l
                for l in local_hdr
            ))

            assert_refused(
                "changed_ablation_flags",
                "ablation_flags mismatch",
                mutate_header=lambda h: [
                    "ablation_flags: -no_check"
                    if l.startswith("ablation_flags: ") else l
                    for l in h
                ],
                mutate_rows=mark_timeout,
            )

            # Negative control: duplicate provenance column in ablation.csv.
            dup_dir = os.path.join(out, "neg_dup_col")
            os.makedirs(dup_dir)
            dup_csv = os.path.join(dup_dir, "ablation.csv")
            dup_md = os.path.join(dup_dir, "ablation.md")
            hdr, fnames, orig_rows = evaluate.read_csv_with_header(csv_path)
            with open(dup_csv, "w", newline="") as f:
                for l in hdr:
                    f.write("# " + l + "\n")
                w = csv.writer(f)
                w.writerow(["flags"] + fnames)
                for r in mark_timeout([dict(x) for x in orig_rows]):
                    w.writerow(["-iterations_timeout 99"] + [r[c] for c in fnames])
            shutil.copy(md_path, dup_md)
            csv_before = read_text(dup_csv)
            md_before = read_text(dup_md)
            res = run_evaluate(["--no-build", "--recheck", "--out", dup_dir])
            self.assertNotEqual(res.returncode, 0)
            self.assertIn("duplicate CSV columns: flags", res.stderr)
            self.assertEqual(read_text(dup_csv), csv_before)
            self.assertEqual(read_text(dup_md), md_before)

            # Negative control: legacy ablation.csv with no `#` header and no
            # flags/fixture_sha256 columns, even with a matching ablation.md.
            legacy_dir = os.path.join(out, "neg_legacy")
            os.makedirs(legacy_dir)
            _, _, orig_rows = evaluate.read_csv_with_header(csv_path)
            legacy_fields = [
                "program", "tier", "strategy", "outcome", "time",
                "baseline", "baseline_time", "detail",
            ]
            legacy_csv = os.path.join(legacy_dir, "ablation.csv")
            with open(legacy_csv, "w", newline="") as f:
                w = csv.DictWriter(f, fieldnames=legacy_fields, extrasaction="ignore")
                w.writeheader()
                for r in mark_timeout([dict(x) for x in orig_rows]):
                    w.writerow(r)
            legacy_md = os.path.join(legacy_dir, "ablation.md")
            shutil.copy(md_path, legacy_md)
            csv_before = read_text(legacy_csv)
            md_before = read_text(legacy_md)
            res = run_evaluate(["--no-build", "--recheck", "--out", legacy_dir])
            self.assertNotEqual(res.returncode, 0)
            self.assertIn("missing CSV columns: budget_hints, flags, fixture_sha256, tags", res.stderr)
            self.assertIn("missing `#` provenance header", res.stderr)
            self.assertEqual(read_text(legacy_csv), csv_before)
            self.assertEqual(read_text(legacy_md), md_before)

    def test_ablation_single_pass_runs_once_and_cannot_pass_for_rechecked(self):
        # Unit check: single-pass runs each cell once without serial retries on
        # differing cells (rejects, other type, timeout), unlike normal --ablation.
        rows = [("broader_guard", "sprint", "", "", "")]
        names = ["strat_reject", "strat_other", "strat_timeout"]
        sources = {"broader_guard": b"let x = 1\n"}
        hashes = {"broader_guard": "a" * 64}
        tc = [
            "invargent: deadbeef",
            "compiler_sha256: " + "1" * 64,
            "profile: release",
            "box: test-box",
        ]

        def run_mocked(*, single_pass, full=False):
            calls = []

            def fake_infer(row, args, disable, source_bytes):
                key = tuple(disable)
                calls.append((row[0], key))
                if not disable:
                    return {
                        "verdict": "accepts", "time": 0.10, "signature": "val x : Int",
                        "reached": list(names), "detail": "", "budget_hints": [],
                    }
                if disable == ["strat_reject"]:
                    return {
                        "verdict": "rejects", "time": 0.15, "signature": None,
                        "reached": [], "detail": "No answer", "budget_hints": ["-num_search_rows"],
                    }
                if disable == ["strat_other"]:
                    return {
                        "verdict": "accepts", "time": 0.12, "signature": "val x : Bool",
                        "reached": [], "detail": "", "budget_hints": [],
                    }
                if disable == ["strat_timeout"]:
                    return {
                        "verdict": "timeout", "time": 180.00, "signature": None,
                        "reached": None, "detail": "", "budget_hints": [],
                    }
                return {
                    "verdict": "accepts", "time": 0.11, "signature": "val x : Int",
                    "reached": [], "detail": "", "budget_hints": [],
                }

            with tempfile.TemporaryDirectory(
                prefix="invargent-single-pass-unit-", dir=temp_parent()
            ) as out:
                args = types.SimpleNamespace(
                    out=out, infer_timeout=180, jobs=2, compiler=None,
                    ablation_full=full, ablation_single_pass=single_pass,
                )
                with mock.patch.object(evaluate, "strategies", return_value=names), \
                     mock.patch.object(evaluate, "snapshot_fixtures", return_value=(sources, hashes)), \
                     mock.patch.object(evaluate, "infer_alone", side_effect=fake_infer), \
                     mock.patch.object(evaluate, "render_ablation"):
                    evaluate.ablation(rows, args, tc)
                csv_name = "ablation_single_pass.csv" if single_pass else "ablation.csv"
                hdr, cols, recs = evaluate.read_csv_with_header(os.path.join(out, csv_name))
                return calls, hdr, cols, recs, os.listdir(out)

        sp_calls, sp_hdr, sp_cols, sp_recs, sp_files = run_mocked(single_pass=True)
        norm_calls, _, _, _, _ = run_mocked(single_pass=False)
        # Default + 3 reached strategies + all = 5 calls in single-pass;
        # normal ablation retries the 3 differing cells serially (8 calls).
        self.assertEqual(len(sp_calls), 5, sp_calls)
        self.assertEqual(len(norm_calls), 8, norm_calls)
        self.assertEqual(sp_files, ["ablation_single_pass.csv"])
        sp_meta = evaluate.parse_header_meta(sp_hdr)
        self.assertEqual(sp_meta["ablation_mode"], "single-pass")
        self.assertTrue(any("not a rechecked evaluation" in line for line in sp_hdr))
        self.assertIn("signature_sha256", sp_cols)
        by_strat = {r["strategy"]: r for r in sp_recs}
        self.assertEqual(by_strat["none"]["signature_sha256"],
                         evaluate.signature_sha256("val x : Int"))
        self.assertEqual(by_strat["strat_other"]["signature_sha256"],
                         evaluate.signature_sha256("val x : Bool"))
        self.assertEqual(by_strat["strat_reject"]["signature_sha256"], "")
        self.assertEqual(by_strat["strat_timeout"]["signature_sha256"], "")

        _, full_hdr, _, _, _ = run_mocked(single_pass=True, full=True)
        self.assertEqual(evaluate.parse_header_meta(full_hdr)["ablation_mode"], "single-pass-full")

        # Live CLI smoke + negative controls ensuring single-pass cannot pass for rechecked.
        with tempfile.TemporaryDirectory(
            prefix="invargent-smoke-single-pass-", dir=temp_parent()
        ) as scratch:
            sp_dir = os.path.join(scratch, "sp1")
            sp2_dir = os.path.join(scratch, "sp2")
            ab_dir = os.path.join(scratch, "ab")
            proc = run_evaluate([
                "--no-build", "--ablation-single-pass", "--jobs", "2",
                "--out", sp_dir,
            ] + SMOKE_PROGRAMS)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            sp_csv = os.path.join(sp_dir, "ablation_single_pass.csv")
            self.assertTrue(os.path.exists(sp_csv))
            self.assertFalse(os.path.exists(os.path.join(sp_dir, "ablation.csv")))
            self.assertFalse(os.path.exists(os.path.join(sp_dir, "ablation.md")))

            # --recheck directly against the single-pass output dir fails (no ablation.csv).
            recheck_missing = run_evaluate(["--no-build", "--recheck", "--out", sp_dir])
            self.assertNotEqual(recheck_missing.returncode, 0)
            self.assertIn("file not found", recheck_missing.stderr)

            # Even if copied to ablation.csv, both --recheck and --ablation-render refuse it
            # for both single-pass and single-pass-full headers.
            for mode_val in ("single-pass", "single-pass-full"):
                with self.subTest(masquerade_mode=mode_val):
                    masq_dir = os.path.join(scratch, "masq-" + mode_val)
                    os.makedirs(masq_dir)
                    raw_text = read_text(sp_csv).replace(
                        "# ablation_mode: single-pass", f"# ablation_mode: {mode_val}"
                    )
                    masq_csv = os.path.join(masq_dir, "ablation.csv")
                    with open(masq_csv, "w", encoding="utf-8", newline="") as f:
                        f.write(raw_text)
                    res_recheck = run_evaluate(["--no-build", "--recheck", "--out", masq_dir])
                    self.assertNotEqual(res_recheck.returncode, 0)
                    self.assertIn(
                        f"single-pass ablation output ({mode_val!r}) cannot be --recheck'd",
                        res_recheck.stderr,
                    )
                    self.assertEqual(read_text(masq_csv), raw_text)

                    res_render = run_evaluate(["--no-build", "--ablation-render", "--out", masq_dir])
                    self.assertNotEqual(res_render.returncode, 0)
                    self.assertIn(
                        f"Cannot --ablation-render single-pass ablation output ({mode_val!r})",
                        res_render.stderr,
                    )
                    self.assertFalse(os.path.exists(os.path.join(masq_dir, "ablation.md")))

            # Comparing two single-pass runs passes under --ablation --fail-on-diff,
            # while comparing against a standard --ablation table fails.
            proc2 = run_evaluate([
                "--no-build", "--ablation-single-pass", "--jobs", "2",
                "--out", sp2_dir,
            ] + SMOKE_PROGRAMS)
            self.assertEqual(proc2.returncode, 0, proc2.stderr)
            same = run_compare(
                sp_csv, os.path.join(sp2_dir, "ablation_single_pass.csv"),
                "--ablation", "--fail-on-diff",
            )
            self.assertEqual(same.returncode, 0, same.stderr)

            proc_ab = run_evaluate([
                "--no-build", "--ablation", "--jobs", "2",
                "--out", ab_dir,
            ] + SMOKE_PROGRAMS)
            self.assertEqual(proc_ab.returncode, 0, proc_ab.stderr)
            vs_ab = run_compare(
                os.path.join(ab_dir, "ablation.csv"), sp_csv,
                "--ablation", "--fail-on-diff",
            )
            self.assertEqual(vs_ab.returncode, 1, vs_ab.stderr)
            self.assertIn("Ablation mode changed: 'reached' -> 'single-pass'", vs_ab.stdout)

            # Conflicting CLI modes are rejected.
            for extra in (
                ["--ablation-single-pass", "--recheck"],
                ["--ablation-single-pass", "--ablation-render"],
                ["--ablation-single-pass", "--reached-only"],
                ["--ablation-single-pass", "--export-only"],
                ["--ablation-single-pass", "--entry", "any"],
                ["--ablation-single-pass", "--check-timeout", "1000"],
            ):
                with self.subTest(conflict=extra):
                    bad = run_evaluate(["--no-build"] + extra)
                    self.assertNotEqual(bad.returncode, 0)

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
            header, fieldnames, csv_rows = evaluate.read_csv_with_header(csv_path)
            meta = evaluate.parse_header_meta(header)
            for key in ("invargent", "compiler_sha256", "z3", "box", "machine", "limits"):
                self.assertTrue(meta.get(key), f"missing {key} in entry_any.csv header")
            expected_limits = (
                "InvarGenT 180 s per program, checker -check_timeout 60000 (60 s), "
                "Horn answer and model checks 900 s per run, "
                "each CHC solver 60 s"
            )
            self.assertEqual(meta["limits"], expected_limits)
            self.assertIn("any_answer_stops_at_json", fieldnames)
            self.assertIn("any_answer_stops_at_int_json", fieldnames)
            self.assertIn("fixture_sha256", fieldnames)
            rows = {r["program"]: r for r in csv_rows}
            self.assertEqual(set(rows), set(SMOKE_PROGRAMS))
            for prog in SMOKE_PROGRAMS:
                self.assertEqual(
                    rows[prog]["fixture_sha256"], evaluate.fixture_sha256(prog)
                )
            self.assertEqual(rows["broader_guard"]["any_expected"], "sat")
            self.assertEqual(rows["broader_guard"]["any_spacer"], "sat")
            self.assertEqual(rows["broader_guard"]["any_spacer_model"], "passes")
            self.assertEqual(rows["liquid_bcopy"]["entries_differ"], "yes")
            self.assertEqual(rows["liquid_bcopy"]["any_expected"], "unsat")
            self.assertEqual(rows["liquid_bcopy"]["any_spacer"], "unsat")
            self.assertEqual(rows["liquid_bcopy"]["any_spacer_int"], "unsat")
            self.assertEqual(
                json.loads(rows["liquid_bcopy"]["any_answer_stops_at_json"]),
                ["the entry of bcopy"],
            )
            first_md = read_text(md_path)
            self.assertIn("- limits: " + expected_limits, first_md)
            self.assertIn("Every definite verdict agrees with the prediction for its reading.", first_md)
            for skipped in ("eldarica", "golem"):
                status = "not run" if shutil.which(evaluate.SOLVERS[skipped]["exe"]) else "not installed"
                line = f"{skipped}: {status}"
                self.assertIn(line, header)
                self.assertIn("- " + line, first_md)

            # Re-render from CSV with empty PATH so neither InvarGenT nor any
            # CHC solver can be invoked.
            os.unlink(md_path)
            env = dict(os.environ, PATH=out)
            render = run_evaluate(["--entry-any-render", "--out", out], env=env)
            self.assertEqual(render.returncode, 0, render.stderr)
            self.assertEqual(read_text(md_path), first_md)

    def test_floor_division_provenance_smoke(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-smoke-floor-", dir=temp_parent()
        ) as out:
            proc = run_floor(["--no-build", "--out", out, "liquid_bcopy"])
            self.assertEqual(proc.returncode, 0, proc.stderr)
            csv_path = os.path.join(out, "floor_division.csv")
            md_path = os.path.join(out, "floor_division.md")
            header, _, rows = evaluate.read_csv_with_header(csv_path)
            meta = evaluate.parse_header_meta(header)
            for key in ("invargent", "compiler_sha256", "z3", "box", "machine", "limits"):
                self.assertTrue(meta.get(key), f"missing {key} in floor_division.csv")
            expected_limits = "InvarGenT 180 s per program, checker -check_timeout 60000 (60 s)"
            self.assertEqual(meta["limits"], expected_limits)
            self.assertEqual(len(rows), 1)
            self.assertEqual(rows[0]["program"], "liquid_bcopy")
            self.assertEqual(rows[0]["flags"], "")
            self.assertEqual(
                rows[0]["fixture_sha256"], evaluate.fixture_sha256("liquid_bcopy")
            )
            md = read_text(md_path)
            self.assertEqual(md.count("- z3: "), 1)
            self.assertIn("- box: ", md)
            self.assertIn("- compiler_sha256: ", md)
            self.assertIn("- limits: " + expected_limits, md)

    def test_results_csv_records_rejection_kind_live(self):
        programs = [
            "diverging_result",
            "pointwise_zip2_harder",
            "liquid_quicksort",
            "non_pointwise_vary",
            "broader_guard",
        ]
        with tempfile.TemporaryDirectory(
            prefix="invargent-rejection-kind-", dir=temp_parent()
        ) as out:
            proc = run_evaluate([
                "--no-build", "--jobs", "2",
                "--solvers", "",
                "--out", out,
            ] + programs)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            _, fields, csv_rows = evaluate.read_csv_with_header(
                os.path.join(out, "results.csv")
            )
            self.assertIn("rejection_kind", fields)
            self.assertIn("budget_hints", fields)
            by_name = {r["program"]: r for r in csv_rows}
            expected = {
                "diverging_result": ("rejects", "value_restriction"),
                "pointwise_zip2_harder": ("rejects", "value_restriction"),
                "liquid_quicksort": ("rejects", "parse_error"),
                "non_pointwise_vary": ("rejects", "search_failure"),
                "broader_guard": ("accepts", ""),
            }
            for prog, (exp_inv, exp_kind) in expected.items():
                self.assertEqual(by_name[prog]["invargent"], exp_inv, prog)
                self.assertEqual(by_name[prog]["rejection_kind"], exp_kind, prog)
            self.assertEqual(
                by_name["non_pointwise_vary"]["detail"],
                "No answer in type: term abduction failed",
            )
            self.assertEqual(
                by_name["non_pointwise_vary"]["budget_hints"],
                "-term_abduction_timeout",
            )
            self.assertEqual(by_name["broader_guard"]["budget_hints"], "")


class RejectionKindTest(unittest.TestCase):
    def test_evaluate_distinguishes_checker_failures_from_tool_errors(self):
        row = ["broader_guard", "sprint", "", "", ""]
        cases = [
            ("Checker: [refuted] 1 obligation fails:", "checker rejects", "refuted"),
            ("Checker: [undecided] solver ran out of its limit", "checker rejects", "undecided"),
            ("Checker: these conclusions cannot hold together with the others sharing "
             "their choice of types:", "checker rejects", "refuted"),
            ("Checker: 4 obligations fail:", "checker rejects", ""),
            ("Checker: f:\n  ∀n. n = n\nChecker: z3 stopped responding", "error", None),
            ('Checker: z3: (error "line 1 column 1: unexpected end of file")', "error", None),
            ("Checker: 4 obligations, 2 solver queries, 0.001s\nUndefined variable f",
             "rejects", None),
        ]
        for export_only in (False, True):
            args = types.SimpleNamespace(
                export_only=export_only, compiler=None, infer_timeout=10,
                check_timeout=60000, entry="inferred", keep=False,
            )
            for diagnostic, outcome, verdict in cases:
                with self.subTest(export_only=export_only, diagnostic=diagnostic):
                    out = f'File "p.gadt", line 1, characters 0-1:\n{diagnostic}\n'
                    with mock.patch.object(evaluate, "run", return_value=(2, out, 0.01)):
                        res = evaluate.evaluate(row, args, [])
                    self.assertEqual(res["invargent"], outcome)
                    self.assertEqual(res.get("checker_verdict"), verdict)
                    self.assertEqual(res["detail"], diagnostic.splitlines()[-1])
                    self.assertEqual(
                        res.get("rejection_kind"), "search_failure" if outcome == "rejects" else None,
                    )

    def test_evaluate_records_signal_killed_run_as_killed(self):
        row = ["broader_guard", "sprint", "", "", ""]
        cases = (
            (-9, ""),
            (-15, ""),
            (-9, "Checker: [refuted] 1 obligation fails:\n"),
            (-9, "Checker: z3 stopped responding\n"),
            (-9, "No answer in num: numerical abduction failed\n"
                 "Perhaps increase the -future_budget parameter.\n"),
        )
        for export_only in (False, True):
            args = types.SimpleNamespace(
                export_only=export_only, compiler=None, infer_timeout=10,
                check_timeout=60000, entry="inferred", keep=False,
            )
            for status, out in cases:
                with self.subTest(export_only=export_only, status=status, out=out):
                    with mock.patch.object(evaluate, "run", return_value=(status, out, 0.01)):
                        res = evaluate.evaluate(row, args, [])
                    self.assertEqual(res["invargent"], "killed")
                    self.assertEqual(res["detail"], f"signal {-status}")
                    for absent in ("checker_verdict", "checker_error",
                                   "rejection_kind", "budget_hints", "horn_export"):
                        self.assertNotIn(absent, res)
                    if not export_only:
                        self.assertEqual(res["signature_sha256"], "")

        for export_only in (False, True):
            with self.subTest(main_export_only=export_only), \
                 tempfile.TemporaryDirectory(dir=temp_parent()) as scratch:
                out_dir = os.path.join(scratch, "results")
                argv = [EVALUATE_PY, "--no-build", "--jobs", "1", "--solvers", "",
                        "--out", out_dir]
                if export_only:
                    argv.append("--export-only")
                argv.append("broader_guard")
                with mock.patch.object(sys, "argv", argv), \
                     mock.patch.object(evaluate, "run", return_value=(-9, "", 0.01)), \
                     mock.patch.object(evaluate, "toolchain", return_value=[]), \
                     contextlib.redirect_stderr(io.StringIO()) as stderr:
                    result = evaluate.main()
                self.assertIsNone(result, stderr.getvalue())
                if export_only:
                    rows = read_csv_rows(os.path.join(out_dir, "export_only.csv"))
                    self.assertEqual(len(rows), 1)
                    self.assertEqual(rows[0]["invargent"], "killed")
                    self.assertEqual(rows[0]["detail"], "signal 9")
                    self.assertEqual(rows[0]["checker_verdict"], "")
                    self.assertEqual(rows[0]["horn_export"], "")
                    self.assertEqual(rows[0]["budget_hints"], "")
                else:
                    rows = read_csv_rows(os.path.join(out_dir, "results.csv"))
                    self.assertEqual(len(rows), 1)
                    self.assertEqual(rows[0]["invargent"], "killed")
                    self.assertEqual(rows[0]["detail"], "signal 9")
                    self.assertEqual(rows[0]["checker_verdict"], "")
                    self.assertEqual(rows[0]["rejection_kind"], "")
                    self.assertEqual(rows[0]["budget_hints"], "")
                    md = read_text(os.path.join(out_dir, "results.md"))
                    _, table = md.split("## Programs\n", 1)
                    header, _, row_line = table.strip().splitlines()
                    cells = dict(zip(
                        [c.strip() for c in header.strip("|").split("|")],
                        [c.strip() for c in row_line.strip("|").split("|")],
                    ))
                    self.assertEqual(cells["InvarGenT"], "killed")
                    self.assertIn("signal 9", cells["note"])

    HORN_TEXT = "; pre_f: description\n" + ONE_RULE_HORN_HEADER + "(check-sat)\n"

    def run_entry_any_main(self, scratch, fake_run):
        """Run evaluate.py --entry any on broader_guard with both z3 solvers,
        `fake_run` standing in for every InvarGenT run. Return main's result,
        its stderr and the --out directory."""
        out = os.path.join(scratch, "results")
        argv = [EVALUATE_PY, "--no-build", "--jobs", "1", "--entry", "any",
                "--solvers", "spacer,spacer_int", "--out", out, "broader_guard"]
        with mock.patch.object(sys, "argv", argv), \
             mock.patch.object(shutil, "which", return_value="z3"), \
             mock.patch.object(evaluate, "toolchain", return_value=[]), \
             mock.patch.object(evaluate, "run", side_effect=fake_run), \
             mock.patch.object(evaluate, "run_split",
                               return_value=(0, "sat\n", "", 0.01)), \
             contextlib.redirect_stdout(io.StringIO()), \
             contextlib.redirect_stderr(io.StringIO()) as stderr:
            result = evaluate.main()
        return result, stderr.getvalue(), out

    def run_horn_check_case(self, scratch, check, entry_any, integer, status, output):
        """Run evaluate.py --entry any on broader_guard, with the Horn check
        `check` in the chosen entry mode and sort answering (status, output)
        and every other run passing. Return main's result, its stderr, the
        --out directory and how many times the chosen check ran."""
        calls = 0

        def fake_run(cmd, timeout, cwd=None):
            nonlocal calls
            # A run that exports writes its file before it checks.
            if "-horn" in cmd:
                path = os.path.join(cwd, cmd[cmd.index("-horn") + 1])
                with open(path, "w", encoding="utf-8") as f:
                    f.write(self.HORN_TEXT)
            if (check in cmd and ("-horn_entry" in cmd) == entry_any
                    and ("-horn_int" in cmd) == integer):
                calls += 1
                return status, output, 0.01
            return 0, "", 0.01

        result, stderr, out = self.run_entry_any_main(scratch, fake_run)
        return result, stderr, out, calls

    def test_horn_checker_tool_errors_stop_table_publication(self):
        # (status, output, the message the error names). A negative status is
        # a death by signal, which reaches no verdict even after a checker
        # diagnostic.
        failures = (
            (2, "Checker: z3 stopped responding\n", "Checker: z3 stopped responding"),
            (2, 'Checker: z3: (error "line 1 column 1: unexpected end of file")\n',
             'Checker: z3: (error "line 1 column 1: unexpected end of file")'),
            (-9, "", "killed by signal 9"),
            (-9, "Checker: [refuted] 1 obligation fails:\n", "killed by signal 9"),
        )
        checks = ("-horn_check_answer", "-horn_model")
        for check, entry_any, integer, (status, output, diagnostic) in product(
            checks, (False, True), (False, True), failures,
        ):
            with self.subTest(check=check, entry_any=entry_any, integer=integer,
                              status=status, output=output), \
                 tempfile.TemporaryDirectory(dir=temp_parent()) as scratch:
                result, stderr, out, calls = self.run_horn_check_case(
                    scratch, check, entry_any, integer, status, output)
                self.assertEqual(result, 1, stderr)
                self.assertIn("error: broader_guard:", stderr)
                self.assertIn(diagnostic, stderr)
                self.assertEqual(calls, 1)
                self.assertFalse(os.path.exists(out))

    def test_horn_check_refutation_is_recorded_as_fails(self):
        # The companion of the signal exits above: a check that exits with
        # the checker's refutation is a verdict, and the tables are written.
        checks = ("-horn_check_answer", "-horn_model")
        for check, entry_any, integer in product(checks, (False, True), (False, True)):
            if check == "-horn_check_answer":
                column = "answer_solves" + ("_int" if integer else "")
            else:
                column = ("spacer_int" if integer else "spacer") + "_model"
            column = ("any_" if entry_any else "") + column
            with self.subTest(check=check, entry_any=entry_any, integer=integer), \
                 tempfile.TemporaryDirectory(dir=temp_parent()) as scratch:
                result, stderr, out, _ = self.run_horn_check_case(
                    scratch, check, entry_any, integer,
                    2, "Checker: [refuted] 1 obligation fails:\n")
                self.assertIsNone(result, stderr)
                rows = read_csv_rows(os.path.join(out, "entry_any.csv"))
                self.assertEqual(rows[0][column], "fails")

    def test_horn_export_retry_stops_on_checker_tool_error(self):
        # The first attempt leaves no export, so the evaluator retries, and the
        # retry meets a checker tool error.
        diagnostic = "Checker: z3 stopped responding"
        for integer in (False, True):
            with self.subTest(integer=integer):
                attempts = []

                def fake_run(cmd, timeout, cwd=None):
                    if ("-horn_entry" in cmd and "-horn_check_answer" in cmd
                            and ("-horn_int" in cmd) == integer):
                        attempts.append(list(cmd))
                        if len(attempts) > 1:
                            return 2, diagnostic + "\n", 0.01
                        return 0, "", 0.01
                    if "-horn" in cmd:
                        path = os.path.join(cwd, cmd[cmd.index("-horn") + 1])
                        with open(path, "w", encoding="utf-8") as f:
                            f.write(SYNTHETIC_HORN_EXPORT)
                    return 0, "", 0.01

                with tempfile.TemporaryDirectory(dir=temp_parent()) as scratch:
                    result, stderr, out = self.run_entry_any_main(scratch, fake_run)
                    self.assertEqual(result, 1, stderr)
                    self.assertIn("error: broader_guard:", stderr)
                    self.assertIn(diagnostic, stderr)
                    self.assertEqual(len(attempts), 2, attempts)
                    self.assertEqual(attempts[0], attempts[1])
                    self.assertFalse(os.path.exists(out))

    def test_malformed_published_horn_export_is_tool_error_across_modes(self):
        # A published export that fails the content check is a tool error in
        # default and --entry any modes too, without retrying.
        truncated = SYNTHETIC_HORN_EXPORT.replace("(check-sat)\n", "")
        targets = [
            "broader_guard.smt2",
            "broader_guard.int.smt2",
            "broader_guard.any.smt2",
            "broader_guard.any.int.smt2",
        ]
        for bad_name in targets:
            with self.subTest(target=bad_name), tempfile.TemporaryDirectory(dir=temp_parent()) as scratch:
                bad_calls = []

                def fake_run(cmd, timeout, cwd=None):
                    if "-horn" in cmd:
                        fname = cmd[cmd.index("-horn") + 1]
                        path = os.path.join(cwd, fname)
                        text = SYNTHETIC_HORN_EXPORT
                        if fname == bad_name:
                            bad_calls.append(list(cmd))
                            text = truncated
                        with open(path, "w", encoding="utf-8") as f:
                            f.write(text)
                    return 0, "", 0.01

                result, stderr, out = self.run_entry_any_main(scratch, fake_run)
                self.assertEqual(result, 1, stderr)
                self.assertIn(f"error: broader_guard: {bad_name}:", stderr)
                self.assertIn("missing final (check-sat)", stderr)
                self.assertEqual(len(bad_calls), 1, bad_calls)
                self.assertFalse(os.path.exists(out))

        # In default / --entry any mode, a malformed initial .smt2 is also a
        # tool error when the compiler times out, exits non-zero, or is killed by a signal.
        for label, exit_status in (("timeout", None), ("nonzero", 1), ("killed", -9)):
            with self.subTest(initial_failure=label), tempfile.TemporaryDirectory(dir=temp_parent()) as scratch:
                def fake_failed_run(cmd, timeout, cwd=None):
                    if "-horn" in cmd:
                        path = os.path.join(cwd, cmd[cmd.index("-horn") + 1])
                        with open(path, "w", encoding="utf-8") as f:
                            f.write(truncated)
                    return exit_status, "No answer in num: failed\n", 0.01

                result, stderr, out = self.run_entry_any_main(scratch, fake_failed_run)
                self.assertEqual(result, 1, stderr)
                self.assertIn("error: broader_guard: broader_guard.smt2:", stderr)
                self.assertIn("missing final (check-sat)", stderr)
                self.assertFalse(os.path.exists(out))

    def test_classify_rejection_and_evaluate_rejection_kind(self):
        long_id = "x" * 150
        long_letrec = (
            f'File "p.gadt", line 1, characters 0-180:\n'
            f"The right-hand side of let rec {long_id} is not a value: "
            "a function, a constructor applied to values, or another variable\n"
        )
        early_letrec = (
            'File "p.gadt", line 1, characters 0-30:\n'
            "The right-hand side of let rec x is not a value: "
            "evaluating it needs x before x is defined\n"
        )
        self.assertEqual(evaluate.classify_rejection(early_letrec), "value_restriction")
        long_gen = (
            f'File "p.gadt", line 1, characters 0-180:\n'
            f"The definition of {long_id} is not a value, "
            "so its type cannot be generalized over a, b\n"
        )
        gen_with_hint = (
            'File "p.gadt", line 5, characters 0-10:\n'
            "The definition of f is not a value, so its type cannot be generalized over a\n"
            "Perhaps increase the -term_abduction_timeout parameter.\n"
        )
        wrapped_unclosed = (
            'File "p.gadt", line 5, characters 0-1:\n'
            'Syntax error: unclosed "(" at line 1, characters 0-1:\n'
            '")" expected at line 5, characters 0-1\n'
        )
        cases = [
            (long_letrec, "value_restriction"),
            (long_gen, "value_restriction"),
            (gen_with_hint, "value_restriction"),
            ('File "p.gadt", line 1, characters 0-1:\nSyntax error\n', "parse_error"),
            ('File "p.gadt", line 1, characters 0-1:\nSyntax error: expected datatype\n', "parse_error"),
            (wrapped_unclosed, "parse_error"),
            ('File "p.gadt", line 1, characters 0-1:\nLexer error: unterminated comment\n', "parse_error"),
            ("Contradiction in num: No admitted call key avoids every guarded band\n", "search_failure"),
            ("No answer in type: assert false is reachable\n", "search_failure"),
            ("Perhaps increase the -num_search_rows parameter.\n", "search_failure"),
            ("Undefined variable foo\n", "search_failure"),
            (long_letrec.splitlines()[1][:160], "search_failure"),
            ("Note: not a value (#261)\n", "search_failure"),
            ("Note: Syntax error in comment\n", "search_failure"),
            ("", "search_failure"),
        ]
        for out_text, expected in cases:
            with self.subTest(expected=expected, out=out_text[:50]):
                self.assertEqual(evaluate.classify_rejection(out_text), expected)

        # Verify evaluate() classifies on the full output before truncating detail,
        # and leaves rejection_kind unset for checker rejects and timeouts.
        row = ["broader_guard", "sprint", "", "", ""]
        eval_args = types.SimpleNamespace(
            export_only=False, compiler=None, infer_timeout=10,
            chc_timeout=10, check_timeout=60000, entry="inferred", keep=False,
        )
        with mock.patch.object(evaluate, "run", return_value=(2, long_gen, 0.01)):
            res = evaluate.evaluate(row, eval_args, [])
        self.assertEqual(res["invargent"], "rejects")
        self.assertEqual(res["rejection_kind"], "value_restriction")
        self.assertEqual(len(res["detail"]), 160)
        self.assertNotIn("is not a value", res["detail"])

        with mock.patch.object(evaluate, "run", return_value=(2, long_letrec, 0.01)):
            res = evaluate.evaluate(row, eval_args, [])
        self.assertEqual(res["invargent"], "rejects")
        self.assertEqual(res["rejection_kind"], "value_restriction")
        self.assertEqual(len(res["detail"]), 160)
        self.assertNotIn("is not a value:", res["detail"])

        with mock.patch.object(evaluate, "run", return_value=(2, wrapped_unclosed, 0.01)):
            res = evaluate.evaluate(row, eval_args, [])
        self.assertEqual(res["invargent"], "rejects")
        self.assertEqual(res["rejection_kind"], "parse_error")

        with mock.patch.object(evaluate, "run", return_value=(2, gen_with_hint, 0.01)):
            res = evaluate.evaluate(row, eval_args, [])
        self.assertEqual(res["invargent"], "rejects")
        self.assertEqual(res["rejection_kind"], "value_restriction")
        self.assertEqual(
            res["detail"],
            "The definition of f is not a value, so its type cannot be generalized over a",
        )
        self.assertEqual(res["budget_hints"], "-term_abduction_timeout")

        search_with_hints = (
            'File "p.gadt", line 10, characters 0-12:\n'
            "No answer in num: numerical abduction failed\n\n"
            "To allow unreachable branches, try -allow_dead_code.\n"
            "Perhaps increase the -num_abduction_timeout parameter.\n"
            "Perhaps increase the -num_search_rows parameter.\n"
            "Perhaps some definition is used with requirements on\n"
            "its inferred postcondition not warranted by the definition.\n"
        )
        for export_only in (False, True):
            with self.subTest(export_only=export_only):
                args_mode = types.SimpleNamespace(
                    export_only=export_only, compiler=None, infer_timeout=10,
                    chc_timeout=10, check_timeout=60000, entry="inferred", keep=False,
                )
                with mock.patch.object(evaluate, "run", return_value=(2, search_with_hints, 0.01)):
                    res = evaluate.evaluate(row, args_mode, [])
                self.assertEqual(res["invargent"], "rejects")
                self.assertEqual(res["rejection_kind"], "search_failure")
                self.assertEqual(res["detail"], "No answer in num: numerical abduction failed")
                self.assertEqual(res["budget_hints"], "-num_abduction_timeout,-num_search_rows")
                if export_only:
                    with tempfile.TemporaryDirectory(
                        prefix="invargent-export-hints-", dir=temp_parent()
                    ) as out:
                        args_mode.out = out
                        with contextlib.redirect_stderr(io.StringIO()):
                            evaluate.write_export_only([res], ["invargent: test"], args_mode)
                        _, exp_fields, exp_rows = evaluate.read_csv_with_header(
                            os.path.join(out, "export_only.csv")
                        )
                    self.assertIn("budget_hints", exp_fields)
                    self.assertEqual(exp_rows[0]["detail"], "No answer in num: numerical abduction failed")
                    self.assertEqual(exp_rows[0]["budget_hints"], "-num_abduction_timeout,-num_search_rows")

        checker_out = 'File "p.gadt", line 1, characters 0-1:\nChecker: [refuted] 1 obligation fails\n'
        with mock.patch.object(evaluate, "run", return_value=(2, checker_out, 0.01)):
            res = evaluate.evaluate(row, eval_args, [])
        self.assertEqual(res["invargent"], "checker rejects")
        self.assertEqual(res["checker_verdict"], "refuted")
        self.assertEqual(res["detail"], "Checker: [refuted] 1 obligation fails")
        self.assertNotIn("rejection_kind", res)
        self.assertNotIn("budget_hints", res)

        # Checkout compiler fails closed on unknown budget hints; an external
        # --compiler binary skips unrecognized hints while keeping known ones.
        unknown_hint_out = (
            'File "p.gadt", line 10, characters 0-12:\n'
            "No answer in num: numerical abduction failed\n"
            "Perhaps increase the -future_budget parameter.\n"
            "Perhaps increase the -num_search_rows parameter.\n"
            "Perhaps increase something else.\n"
        )
        with mock.patch.object(evaluate, "run_split", return_value=(2, unknown_hint_out, "", 0.01)):
            with self.assertRaises(ValueError):
                evaluate.evaluate(row, eval_args, [])
            supplied_args = types.SimpleNamespace(
                export_only=True, compiler="/other/invargent", infer_timeout=10,
                chc_timeout=10, check_timeout=60000, entry="inferred", keep=False,
            )
            res = evaluate.evaluate(row, supplied_args, [])
        self.assertEqual(res["invargent"], "rejects")
        self.assertEqual(res["detail"], "No answer in num: numerical abduction failed")
        self.assertEqual(res["budget_hints"], "-num_search_rows")

        with mock.patch.object(evaluate, "run", return_value=(None, "", 10.0)):
            res = evaluate.evaluate(row, eval_args, [])
        self.assertEqual(res["invargent"], "timeout")
        self.assertNotIn("rejection_kind", res)
        self.assertNotIn("budget_hints", res)

    def test_gen_numbers_reads_rejection_kind_column_and_fails_closed(self):
        header, base_cols, base_rows = evaluate.read_csv_with_header(
            os.path.join(ROOT, "bench", "results", "results.csv")
        )
        base_macros = _parse_tex_macros(read_text(os.path.join(ROOT, "doc", "icfp27", "numbers.tex")))
        base_vr = int(base_macros["AllValueRestriction"])
        base_pe = int(base_macros["AllParseErrors"])
        base_sf = int(base_macros["AllSearchFails"])

        self.assertIn("rejection_kind", base_cols)

        with tempfile.TemporaryDirectory(
            prefix="invargent-gen-numbers-rk-", dir=temp_parent()
        ) as tmp:
            # 1. Exact parity on the committed rows.
            proc, out_dir = _gen_numbers_on_rows(
                tmp, header, base_cols, base_rows
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            for fn in ("numbers.tex", "tables.tex"):
                self.assertEqual(
                    Path(out_dir, fn).read_bytes(),
                    Path(ROOT, "doc", "icfp27", fn).read_bytes(),
                    fn,
                )

            # 2. Structured rejection_kind overrides truncated or empty detail,
            #    including an identifier so long that "is not a value" fell past
            #    the 160-character detail cut.
            overridden = [dict(r) for r in base_rows]
            for r in overridden:
                if r["program"] == "non_pointwise_vary":
                    r["detail"] = ("The definition of " + "x" * 150)[:160]
                    r["rejection_kind"] = "value_restriction"
                elif r["program"] == "pointwise_head":
                    r["detail"] = ""
                    r["rejection_kind"] = "parse_error"
            proc, out_dir = _gen_numbers_on_rows(
                tmp, header, base_cols, overridden
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            got = _parse_tex_macros(read_text(os.path.join(out_dir, "numbers.tex")))
            tables = read_text(os.path.join(out_dir, "tables.tex"))
            self.assertEqual(int(got["AllValueRestriction"]), base_vr + 1)
            self.assertEqual(int(got["AllParseErrors"]), base_pe + 1)
            self.assertEqual(int(got["AllSearchFails"]), base_sf - 2)
            self.assertIn(r"\texttt{non\_\allowbreak pointwise\_\allowbreak vary}", got["ValueRestrictionList"])
            self.assertIn(r"\texttt{pointwise\_\allowbreak head}", got["ParseErrorList"])
            tables = tables.replace(r"\allowbreak ", "")
            vary_line = next(l for l in tables.splitlines() if r"\texttt{non\_pointwise\_vary} &" in l)
            self.assertIn(" & value restr. & ", vary_line)
            head_line = next(l for l in tables.splitlines() if r"\texttt{pointwise\_head} &" in l)
            self.assertIn(" & parse error & ", head_line)

            # 3. With rejection_kind present, detail column is not required.
            cols_no_detail = [c for c in base_cols if c != "detail"]
            proc, out_dir = _gen_numbers_on_rows(
                tmp, header, cols_no_detail, overridden
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            got_no_detail = _parse_tex_macros(read_text(os.path.join(out_dir, "numbers.tex")))
            self.assertEqual(int(got_no_detail["AllValueRestriction"]), base_vr + 1)
            self.assertEqual(int(got_no_detail["AllParseErrors"]), base_pe + 1)
            self.assertEqual(int(got_no_detail["AllSearchFails"]), base_sf - 2)

            # 4. Fail-closed negative controls when rejection_kind is present.
            def mutate_one(target_prog, new_kind, new_invargent=None):
                copy = [dict(r) for r in base_rows]
                for r in copy:
                    if r["program"] == target_prog:
                        if new_invargent is not None:
                            r["invargent"] = new_invargent
                        r["rejection_kind"] = new_kind
                return copy

            negative_cases = [
                ("blank_on_rejects", mutate_one("non_pointwise_vary", ""), "invalid rejection_kind"),
                ("unknown_on_rejects", mutate_one("non_pointwise_vary", "typo"), "invalid rejection_kind"),
                ("nonblank_on_accepts", mutate_one("liquid_bcopy", "value_restriction"), "unexpected rejection_kind"),
                ("nonblank_on_checker", mutate_one("non_pointwise_vary", "search_failure", "checker rejects"), "unexpected rejection_kind"),
                ("nonblank_on_timeout", mutate_one("non_pointwise_vary", "search_failure", "timeout"), "unexpected rejection_kind"),
            ]
            for label, bad_rows, expected_msg in negative_cases:
                with self.subTest(label=label):
                    proc, _ = _gen_numbers_on_rows(
                        tmp, header, base_cols, bad_rows
                    )
                    self.assertNotEqual(proc.returncode, 0, label)
                    self.assertIn(expected_msg, proc.stderr, label)

            # A signal-killed row fails closed cleanly before writing any TeX files.
            proc, killed_out = _gen_numbers_on_rows(
                tmp, header, base_cols,
                mutate_one("non_pointwise_vary", "", "killed"),
                out_name="out-killed",
            )
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("unsupported invargent outcome", proc.stderr)
            self.assertNotIn("Traceback", proc.stderr)
            self.assertEqual(os.listdir(killed_out), [])

            # Duplicate rejection_kind column fails closed.
            proc, _ = _gen_numbers_on_rows(
                tmp, header, base_cols + ["rejection_kind"], base_rows, out_name="out-dup"
            )
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("duplicate CSV columns", proc.stderr)

            # Truncated CSV row missing its rejection_kind cell fails closed.
            truncated_csv = ",".join(base_cols) + "\nnon_pointwise_vary,sprint,rejects\n"
            proc, _ = _gen_numbers_on_raw(
                tmp, truncated_csv.encode("utf-8"), out_name="out-trunc"
            )
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("missing 'rejection_kind' cell", proc.stderr)

            # 5. compare.py treats rejection_kind as a verdict field.
            left = os.path.join(tmp, "left.csv")
            right = os.path.join(tmp, "right.csv")
            for p, rk in ((left, "search_failure"), (right, "value_restriction")):
                with open(p, "w", encoding="utf-8", newline="") as f:
                    f.write("# invargent: abc\n")
                    f.write("program,fixture_sha256,flags,invargent,rejection_kind\n")
                    f.write(f"p1,hash1,,rejects,{rk}\n")
            cmp_proc = run_compare(left, right)
            self.assertEqual(cmp_proc.returncode, 0, cmp_proc.stderr)
            self.assertIn(
                "verdict changed: rejection_kind ('search_failure' -> 'value_restriction')",
                cmp_proc.stdout,
            )


class EntryAnyControlsTest(unittest.TestCase):
    def test_answer_check_times_and_near_cap_report(self):
        horn_text = (
            "; pre_f: description\n"
            "; Clauses: 1 rules, 1 queries.\n"
            "; Existential heads: 0.\n"
            "; Quantified bodies: 0.\n"
            "(assert (forall ((n Int)) (=> (>= n 0) (pre_f n))))\n"
            "(check-sat)\n"
        )
        for complete in (True, False):
            with self.subTest(complete=complete), tempfile.TemporaryDirectory(
                dir=temp_parent()
            ) as out:
                any_attempts = []

                def fake_run(cmd, timeout, cwd=None, stdin=None):
                    self.assertEqual(timeout, 100 if "-horn_check_answer" in cmd else 12)
                    any_entry = "-horn_entry" in cmd
                    integer = "-horn_int" in cmd
                    if any_entry and not integer:
                        any_attempts.append(cmd)
                        if len(any_attempts) == 1:
                            return 1, "", 99.0  # No export, so retry.
                    if "-horn" in cmd and (not any_entry or not integer or complete):
                        with open(os.path.join(cwd, cmd[cmd.index("-horn") + 1]), "w") as f:
                            f.write(horn_text)
                    if any_entry:
                        return (None, "", 100.02) if integer else (0, "", 0.75)
                    return 0, "", 95.0 if integer else 94.99

                args = types.SimpleNamespace(
                    out=out, infer_timeout=12, answer_timeout=100, chc_timeout=60, entry="any",
                    compiler=None, check_timeout=None, export_only=False, keep=False,
                )
                solvers = ["spacer", "spacer_int"]
                row = ["broader_guard", "sprint", "", "", ""]
                with mock.patch.object(evaluate, "run", side_effect=fake_run), \
                     mock.patch.object(evaluate, "solve"):
                    result = evaluate.evaluate(row, args, solvers)
                self.assertEqual(len(any_attempts), 2)

                evaluate.write_entry_any([result], solvers, ["test: 1"], args)
                [recorded] = read_csv_rows(os.path.join(out, "entry_any.csv"))
                self.assertEqual(recorded["answer_solves_time"], "94.99")
                self.assertEqual(recorded["answer_solves_int_time"], "95.00")
                self.assertEqual(recorded["any_answer_solves_time"], "0.75")
                self.assertEqual(recorded["any_answer_solves_int_time"], "100.02")
                self.assertEqual(recorded["any_answer_solves_int"], "timeout" if complete else "")

                md_path = os.path.join(out, "entry_any.md")
                before = read_text(md_path)
                self.assertIn("## Answer checks near their wall-clock cap", before)
                self.assertIn("`broader_guard` · `answer_solves_int` · 95.00 s (cap 100 s)", before)
                self.assertIn("`broader_guard` · `any_answer_solves_int` · 100.02 s (cap 100 s)", before)
                self.assertNotIn("`broader_guard` · `answer_solves`", before)
                self.assertNotIn("`broader_guard` · `any_answer_solves`", before)
                evaluate.render_entry_any(out)
                self.assertEqual(read_text(md_path), before)

    def test_near_cap_threshold_with_fractional_answer_timeout(self):
        row = {"program": "p", "answer_solves_time": "15.76",
               "answer_solves_int_time": "15.77"}
        args = types.SimpleNamespace(infer_timeout=4, check_timeout=1050, chc_timeout=60)
        header = [evaluate.limits_line(args)]
        self.assertEqual(
            evaluate.near_cap_answer_checks([row], header),
            ["- `p` · `answer_solves_int` · 15.77 s (cap 16.6 s)"],
        )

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
            self.assertIn("eldarica", proc.stderr)

            empty = run_evaluate([
                "--no-build", "--entry", "any",
                "--solvers", "",
                "--out", out,
                "liquid_bsearch",
            ])
            self.assertNotEqual(empty.returncode, 0)
            self.assertIn(
                "--entry any requires at least one installed requested CHC solver",
                empty.stderr,
            )

            unknown = run_evaluate([
                "--no-build", "--entry", "any",
                "--solvers", "no_such_solver",
                "--out", out,
                "liquid_bsearch",
            ])
            self.assertNotEqual(unknown.returncode, 0)
            self.assertIn("unknown solver(s)", unknown.stderr)
            self.assertIn("no_such_solver", unknown.stderr)

    def test_entry_any_rejects_ablation_combination(self):
        proc = run_evaluate(["--no-build", "--entry", "any", "--ablation"])
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn("--entry any cannot be combined with an ablation mode", proc.stderr)
        proc2 = run_evaluate(["--entry-any-render", "--ablation"])
        self.assertNotEqual(proc2.returncode, 0)
        self.assertIn("--entry-any-render cannot be combined with an ablation mode", proc2.stderr)

    def test_entry_any_render_recomputes_per_reading_and_preserves_provenance(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-render-entry-", dir=temp_parent()
        ) as out:
            # Record historical solver provenance and deliberately stale
            # any_expected / any_expected_int values alongside structured JSON
            # diagnostics containing an unbracketed "; " inside one item.
            csv_path = os.path.join(out, "entry_any.csv")
            cols = [
                "program", "tier", "predicates", "rules", "queries", "roots",
                "root_preconditions", "entries_differ", "any_export",
                "answer_solves", "answer_solves_int",
                "any_answer_solves", "any_answer_stops_at",
                "any_answer_stops_at_json", "any_expected",
                "any_answer_solves_int", "any_answer_stops_at_int",
                "any_answer_stops_at_int_json", "any_expected_int",
                "spacer", "spacer_time", "spacer_model",
                "any_spacer", "any_spacer_time", "any_spacer_model",
                "spacer_int", "spacer_int_time", "spacer_int_model",
                "any_spacer_int", "any_spacer_int_time", "any_spacer_int_model",
                "any_export_note", "flags", "fixture_sha256",
            ]
            prov = [
                "date: 2026-11-30T23:44:41",
                "invargent: 0123456789abcdef0123456789abcdef01234567",
                "compiler_sha256: " + "a" * 64,
                "ocaml: 5.3.0",
                "z3: Z3 version 4.12.0 - 64 bit",
                "box: archived-box",
                "machine: Linux, Test CPU, 8 cores",
                "spacer: Z3 version 4.12.0 - 64 bit",
                "spacer_int: Z3 version 4.12.0 - 64 bit",
                "eldarica: not installed",
                "golem: not installed",
                "limits: InvarGenT 90 s per program, each CHC solver 30 s",
            ]
            real_stops = ["the entry of f; solver detail"]
            int_stops = ["the entry of f; solver detail", "the definition of g"]
            with open(csv_path, "w", newline="") as f:
                for l in prov:
                    f.write("# " + l + "\n")
                w = csv.DictWriter(f, fieldnames=cols)
                w.writeheader()
                w.writerow({
                    "program": "semi_split",
                    "tier": "sprint",
                    "predicates": "1",
                    "rules": "2",
                    "queries": "1",
                    "roots": "f",
                    "root_preconditions": "f: 0 <= n",
                    "entries_differ": "yes",
                    "any_export": "ok",
                    "answer_solves": "passes",
                    "answer_solves_int": "passes",
                    "any_answer_solves": "fails",
                    "any_answer_stops_at": "; ".join(real_stops),
                    "any_answer_stops_at_json": json.dumps(real_stops),
                    # Deliberately blank: must be recomputed as "unsat".
                    "any_expected": "",
                    "any_answer_solves_int": "fails",
                    "any_answer_stops_at_int": "; ".join(int_stops),
                    "any_answer_stops_at_int_json": json.dumps(int_stops),
                    # Deliberately stale "unsat": must be recomputed as "".
                    "any_expected_int": "unsat",
                    "spacer": "sat",
                    "spacer_time": "0.01",
                    "spacer_model": "passes",
                    "any_spacer": "unsat",
                    "any_spacer_time": "0.01",
                    "any_spacer_model": "",
                    "spacer_int": "sat",
                    "spacer_int_time": "0.01",
                    "spacer_int_model": "passes",
                    "any_spacer_int": "unsat",
                    "any_spacer_int_time": "0.01",
                    "any_spacer_int_model": "",
                    "any_export_note": "",
                    "flags": "",
                    "fixture_sha256": "b" * 64,
                })
            env = dict(os.environ, PATH=out)
            proc = run_evaluate(["--entry-any-render", "--out", out], env=env)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            md = read_text(os.path.join(out, "entry_any.md"))
            for expected_line in prov:
                self.assertIn("- " + expected_line, md)
            # Real reading recomputed "unsat" (agrees with any_spacer=unsat).
            self.assertNotIn("| semi_split | spacer |", md)
            # Integer reading recomputed "" because of "the definition of g".
            self.assertIn(
                "| semi_split | spacer_int | no prediction | unsat | "
                "InvarGenT's answer check fails at the entry of f; solver detail; "
                "the definition of g |",
                md,
            )

    def test_entry_any_markdown_lists_uncompared_rows(self):
        rows = [
            {"program": "changed", "tier": "sprint", "entries_differ": "yes"},
            {"program": "parse_failure", "tier": "sprint", "entries_differ": "",
             "any_export_note": "clause comparison failed: unexpected \\|\nat end of input"},
            {"program": "missing_export", "tier": "sprint"},
            {"program": "unchanged", "tier": "gadt", "entries_differ": "no",
             "any_export_note": "unchanged.any.smt2: exported on a second try"},
        ]
        md = evaluate.entry_any_markdown(
            rows, ["spacer"], ["clause_comparison: alpha-normalized"])
        self.assertIn("| gadt | 1 | 0 |", md)
        self.assertIn("| sprint | 3 | 1 (2 not compared) |", md)
        self.assertIn("| all | 4 | 1 (2 not compared) |", md)
        self.assertIn(
            "## Uncompared exports\n\n"
            "| program | export note |\n"
            "|---|---|\n"
            r"| parse_failure | clause comparison failed: unexpected \\\| at end of input |"
            "\n"
            "| missing_export |  |\n\n",
            md,
        )

    def test_solver_diagnostic_escapes_backslash_before_pipe(self):
        # Escaping the pipe alone would render `\|` as `\\|`: an escaped
        # backslash, then a cell boundary.
        stop = r"the definition of g \| h"
        row = {"program": "p", "tier": "sprint", "entries_differ": "no",
               "any_answer_solves": "fails", "any_answer_stops_at": [stop],
               "any_spacer": "unsat"}
        md = evaluate.entry_any_markdown([row], ["spacer"], [])
        self.assertIn(
            "| p | spacer | no prediction | unsat | "
            r"InvarGenT's answer check fails at the definition of g \\\| h |",
            md,
        )
        result = dict(program="p", tier="sprint", invargent="checker rejects",
                      detail=stop)
        args = types.SimpleNamespace(infer_timeout=180, chc_timeout=60)
        with mock.patch.object(evaluate, "dsolve_table", return_value={}), \
             mock.patch.object(evaluate, "liquidhaskell_table", return_value={}):
            md = evaluate.markdown([result], ["spacer"], [], args)
        self.assertIn(r"|  the definition of g \\\| h |", md)

    def test_entry_any_undecided_table_escapes_cells(self):
        # Every cell in the Undecided table goes through markdown_cell:
        # backslashes, pipes, and `\|` must all be escaped in order.
        diag = r"error: a \ b | c \| d"
        inferred = r"unknown: x \ y | z \| w"
        row = {
            "program": r"prog\a|b\|c",
            "tier": "sprint",
            "entries_differ": "no",
            "any_expected": r"exp\1|2\|3",
            "any_spacer": diag,
            "spacer": inferred,
        }
        md = evaluate.entry_any_markdown([row], ["spacer"], [])
        self.assertIn(
            "Undecided under `-horn_entry any`:\n\n"
            "| program | solver | expected | any | inferred |\n"
            "|---|---|---|---|---|\n"
            r"| prog\\a\|b\\\|c | spacer | exp\\1\|2\\\|3 "
            r"| error: a \\ b \| c \\\| d "
            r"| unknown: x \\ y \| z \\\| w |"
            "\n",
            md,
        )

    def test_entry_any_render_legacy_csv(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-render-legacy-", dir=temp_parent()
        ) as out:
            with open(os.path.join(out, "entry_any.csv"), "w", newline="") as f:
                f.write("# invargent: 2b7ffa1b5a2ae5f93a4cb86ade12561f4d056794\n")
                rows = csv.writer(f)
                rows.writerow(["program", "tier", "entries_differ", "answer_solves",
                               "any_answer_solves", "any_answer_stops_at", "spacer",
                               "spacer_model", "any_spacer"])
                rows.writerow(["constructor_value_bounds", "sprint", "yes", "fails",
                               "fails", "the definition of unpack; the entry of use",
                               "sat", "passes", "unsat"])
                rows.writerow(["missing_export", "sprint", "", "passes", "", "",
                               "sat", "passes", "error"])
            env = dict(os.environ, PATH=out)
            proc = run_evaluate(["--entry-any-render", "--out", out], env=env)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            md = read_text(os.path.join(out, "entry_any.md"))
            self.assertIn("- invargent: 2b7ffa1b5a2ae5f93a4cb86ade12561f4d056794", md)
            self.assertIn("**Of the 2 problems, 1 received an unsat verdict", md)
            # The blank entries_differ cell counts as not compared, under the
            # legacy column label.
            self.assertIn(
                "| tier | problems | export text differs | answer stops at an entry |"
                " unsat by some solver | unsat by every solver | spacer, inferred |"
                " spacer, any |\n"
                "|---|---|---|---|---|---|---|---|\n"
                "| sprint | 2 | 1 (1 not compared) |",
                md,
            )
            self.assertIn("| all | 2 | 1 (1 not compared) |", md)
            self.assertIn("differ textually (including binder numbering", md)
            self.assertNotIn("which happens when a root's inferred scheme has a numeric constraint", md)
            self.assertIn("| constructor_value_bounds | spacer | no prediction | unsat |", md)
            self.assertIn("| missing_export |  |\n", md)

            # With the alpha-normalized provenance marker, --entry-any-render
            # restores the "entry clauses change" label and caption.
            alpha_dir = os.path.join(out, "alpha")
            os.makedirs(alpha_dir)
            with open(os.path.join(alpha_dir, "entry_any.csv"), "w", newline="") as f:
                f.write("# invargent: 2b7ffa1b5a2ae5f93a4cb86ade12561f4d056794\n")
                f.write("# clause_comparison: alpha-normalized\n")
                rows = csv.writer(f)
                rows.writerow(["program", "tier", "entries_differ", "answer_solves",
                               "any_answer_solves", "any_answer_stops_at", "spacer",
                               "spacer_model", "any_spacer"])
                rows.writerow(["constructor_value_bounds", "sprint", "yes", "fails",
                               "fails", "the definition of unpack; the entry of use",
                               "sat", "passes", "unsat"])
            proc_alpha = run_evaluate(["--entry-any-render", "--out", alpha_dir], env=env)
            self.assertEqual(proc_alpha.returncode, 0, proc_alpha.stderr)
            md_alpha = read_text(os.path.join(alpha_dir, "entry_any.md"))
            self.assertIn("- clause_comparison: alpha-normalized", md_alpha)
            self.assertIn("| tier | problems | entry clauses change |", md_alpha)
            self.assertIn(
                "differ up to bound-variable renaming, which happens when a root's inferred scheme has a numeric constraint",
                md_alpha,
            )
            self.assertNotIn("export text differs", md_alpha)
            self.assertNotIn("## Uncompared exports", md_alpha)

    def test_entry_any_render_fails_closed_on_malformed_csv(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-render-bad-", dir=temp_parent()
        ) as out:
            # 1. Missing provenance header.
            no_hdr = os.path.join(out, "no_hdr")
            os.makedirs(no_hdr)
            with open(os.path.join(no_hdr, "entry_any.csv"), "w") as f:
                f.write("program,tier,entries_differ,answer_solves,any_answer_solves,"
                        "any_answer_stops_at,spacer,any_spacer\n")
            res = run_evaluate(["--entry-any-render", "--out", no_hdr])
            self.assertNotEqual(res.returncode, 0)
            self.assertIn("no provenance header", res.stderr)
            self.assertFalse(os.path.exists(os.path.join(no_hdr, "entry_any.md")))

            # 2. Malformed JSON in structured diagnostic column.
            bad_json = os.path.join(out, "bad_json")
            os.makedirs(bad_json)
            with open(os.path.join(bad_json, "entry_any.csv"), "w") as f:
                f.write("# invargent: deadbeef\n")
                f.write("program,tier,entries_differ,answer_solves,any_answer_solves,"
                        "any_answer_stops_at,any_answer_stops_at_json,"
                        "any_answer_stops_at_int,any_answer_stops_at_int_json,"
                        "spacer,any_spacer\n")
                f.write("p,sprint,yes,passes,fails,the entry of f,{not json,,,sat,unsat\n")
            res2 = run_evaluate(["--entry-any-render", "--out", bad_json])
            self.assertNotEqual(res2.returncode, 0)
            self.assertIn("invalid JSON", res2.stderr)
            self.assertFalse(os.path.exists(os.path.join(bad_json, "entry_any.md")))

            # 3. Non-empty text column with empty JSON column.
            missing_json = os.path.join(out, "missing_json")
            os.makedirs(missing_json)
            with open(os.path.join(missing_json, "entry_any.csv"), "w") as f:
                f.write("# invargent: deadbeef\n")
                f.write("program,tier,entries_differ,answer_solves,any_answer_solves,"
                        "any_answer_stops_at,any_answer_stops_at_json,"
                        "any_answer_stops_at_int,any_answer_stops_at_int_json,"
                        "spacer,any_spacer\n")
                f.write("p,sprint,yes,passes,fails,the entry of f,,,,sat,unsat\n")
            res3 = run_evaluate(["--entry-any-render", "--out", missing_json])
            self.assertNotEqual(res3.returncode, 0)
            self.assertIn("without structured any_answer_stops_at_json", res3.stderr)
            self.assertFalse(os.path.exists(os.path.join(missing_json, "entry_any.md")))

            # 4. Partial JSON schema (only one of the two *_json columns present).
            partial_json = os.path.join(out, "partial_json")
            os.makedirs(partial_json)
            with open(os.path.join(partial_json, "entry_any.csv"), "w") as f:
                f.write("# invargent: deadbeef\n")
                f.write("program,tier,entries_differ,answer_solves,any_answer_solves,"
                        "any_answer_stops_at,any_answer_stops_at_json,"
                        "spacer,any_spacer\n")
                f.write('p,sprint,yes,passes,fails,the entry of f,"[""the entry of f""]",sat,unsat\n')
            res4 = run_evaluate(["--entry-any-render", "--out", partial_json])
            self.assertNotEqual(res4.returncode, 0)
            self.assertIn("only one structured diagnostic JSON column", res4.stderr)
            self.assertFalse(os.path.exists(os.path.join(partial_json, "entry_any.md")))

            # 5. Truncated CSV row leaves existing entry_any.md intact.
            trunc = os.path.join(out, "trunc")
            os.makedirs(trunc)
            existing_md = os.path.join(trunc, "entry_any.md")
            with open(existing_md, "w") as f:
                f.write("existing report\n")
            with open(os.path.join(trunc, "entry_any.csv"), "w") as f:
                f.write("# invargent: deadbeef\n")
                f.write("program,tier,entries_differ,answer_solves,any_answer_solves,"
                        "any_answer_stops_at,spacer,any_spacer,any_spacer_time\n")
                f.write("p,sprint,yes,passes,passes,,sat,sat\n")
            res5 = run_evaluate(["--entry-any-render", "--out", trunc])
            self.assertNotEqual(res5.returncode, 0)
            self.assertIn("malformed CSV row", res5.stderr)
            self.assertEqual(read_text(existing_md), "existing report\n")

            # 6. Unknown clause_comparison provenance value fails closed.
            bad_cmp = os.path.join(out, "bad_cmp")
            os.makedirs(bad_cmp)
            with open(os.path.join(bad_cmp, "entry_any.csv"), "w") as f:
                f.write("# invargent: deadbeef\n")
                f.write("# clause_comparison: bogus\n")
                f.write("program,tier,entries_differ,answer_solves,any_answer_solves,"
                        "any_answer_stops_at,spacer,any_spacer\n")
                f.write("p,sprint,no,passes,passes,,sat,sat\n")
            res6 = run_evaluate(["--entry-any-render", "--out", bad_cmp])
            self.assertNotEqual(res6.returncode, 0)
            self.assertIn("unknown clause_comparison mode", res6.stderr)
            self.assertFalse(os.path.exists(os.path.join(bad_cmp, "entry_any.md")))

    def test_recheck_checks_binary_before_strategies(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-recheck-bin-", dir=temp_parent()
        ) as out:
            broader_hash = evaluate.fixture_sha256("broader_guard")
            with mock.patch.object(evaluate, "invargent_rev", return_value="rev1"), \
                 mock.patch.object(evaluate, "current_box", return_value="test-box"), \
                 mock.patch.object(evaluate, "EXE", sys.executable), \
                 mock.patch.object(evaluate, "file_sha256", return_value="b" * 64) as digest, \
                 mock.patch.object(evaluate, "compiler_profile", return_value="dev") as profile, \
                 mock.patch.object(evaluate, "strategies") as listing:
                bin_csv = os.path.join(out, "ablation.csv")
                with open(bin_csv, "w", newline="") as f:
                    f.write("# invargent: rev1\n")
                    f.write("# compiler_sha256: " + "a" * 64 + "\n")
                    f.write("# profile: release\n")
                    f.write("# box: test-box\n")
                    f.write("# strategies: combined_guards\n")
                    f.write("# ablation_flags: " + " ".join(evaluate.ABLATION_FLAGS) + "\n")
                    f.write("# ablation_mode: reached\n")
                    f.write("# limit: InvarGenT 180 s per run, 1 runs in parallel\n")
                    w = csv.DictWriter(f, fieldnames=list(evaluate.ABLATION_REQUIRED_COLS))
                    w.writeheader()
                    w.writerow({
                        "program": "broader_guard",
                        "tier": "sprint",
                        "strategy": "none",
                        "outcome": "accepts",
                        "time": "0.01",
                        "baseline": "accepts",
                        "baseline_time": "0.01",
                        "detail": "reached: ",
                        "budget_hints": "",
                        "flags": "",
                        "fixture_sha256": broader_hash,
                        "tags": "",
                    })
                by_name = {"broader_guard": ["broader_guard", "sprint", "", "", ""]}
                with self.assertRaises(SystemExit) as cm:
                    evaluate.verify_ablation_inputs(bin_csv, by_name)
                self.assertIn("compiler_sha256 mismatch", str(cm.exception))
                profile.assert_not_called()
                digest.return_value = "a" * 64
                # The header may claim a release build that the binary is not.
                with self.assertRaisesRegex(SystemExit, "expected a release build, found profile 'dev'"):
                    evaluate.verify_ablation_inputs(bin_csv, by_name)
                listing.assert_not_called()
                profile.return_value = "release"
                listing.side_effect = evaluate.ToolError("-list_strategies: timed out")
                with self.assertRaises(SystemExit) as cm:
                    evaluate.verify_ablation_inputs(bin_csv, by_name)
                self.assertEqual(str(cm.exception),
                                 f"Cannot --recheck {bin_csv}: -list_strategies: timed out")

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
                return "fails", multi, True, 0.01

            def fake_solve(res_arg, prefix, *rest):
                res_arg[prefix + "spacer"] = "unsat"

            res = {"program": "semi", "tier": "sprint", "answer_solves": "passes"}
            st = evaluate.horn_stats(horn_default)
            args = types.SimpleNamespace(infer_timeout=180, chc_timeout=60)
            with mock.patch.object(evaluate, "export_and_check_answer", side_effect=fake_export), \
                 mock.patch.object(evaluate, "solve", side_effect=fake_solve):
                evaluate.entry_any(res, "semi", st, horn_default, ["spacer"], [], work, args)
            self.assertEqual(res["any_expected"], "unsat")
            self.assertEqual(evaluate.disagreements([res], ["spacer"]), [])

    def test_clauses_of_alpha_normalizes_binders(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-clauses-alpha-", dir=temp_parent()
        ) as work:
            def write_smt(name, text):
                p = os.path.join(work, name)
                with open(p, "w", encoding="utf-8") as f:
                    f.write(text)
                return p

            # 1. Renumbered-but-equal pair (the PR #297 gensym shift) and
            #    binder-order flip across a digit boundary (%98/%99 vs %99/%100).
            inf = write_smt(
                "inf.smt2",
                "; Clauses: 2 rules, 0 queries.\n"
                "; Existential heads: 0.\n"
                "; Quantified bodies: 0.\n"
                "; Entries (-horn_entry inferred): climb\n"
                "(set-logic HORN)\n"
                "(declare-fun |post_1| (Int Int) Bool)\n"
                "(declare-fun |pre_climb| (Int) Bool)\n"
                "(assert (forall ((|i_~2598| Int) (|i_~2599| Int) (|i_n~2561| Int)) "
                "(=> (and (|pre_climb| |i_n~2561|) (= |i_~2598| (+ 1 |i_~2599|))) "
                "(|post_1| |i_~2598| |i_~2599|))))\n"
                "(assert (forall ((|i_n~2561| Int)) (=> true (|pre_climb| |i_n~2561|))))\n"
                "(check-sat)\n",
            )
            any_renum = write_smt(
                "any_renum.smt2",
                "; Clauses: 2 rules, 0 queries.\n"
                "; Existential heads: 0.\n"
                "; Quantified bodies: 0.\n"
                "; Entries (-horn_entry any): climb\n"
                "(set-logic HORN)\n"
                "(declare-fun |post_1| (Int Int) Bool)\n"
                "(declare-fun |pre_climb| (Int) Bool)\n"
                "(assert (forall ((|i_~25100| Int) (|i_~2599| Int) (|i_n~2561| Int)) "
                "(=> (and (|pre_climb| |i_n~2561|) (= |i_~2599| (+ 1 |i_~25100|))) "
                "(|post_1| |i_~2599| |i_~25100|))))\n"
                "(assert (forall ((|i_n~2562| Int)) (=> true (|pre_climb| |i_n~2562|))))\n"
                "(check-sat)\n",
            )
            self.assertEqual(evaluate.clauses_of(inf), evaluate.clauses_of(any_renum))

            # Wire the renumbered pair through entry_any itself to verify entries_differ="no".
            with open(os.path.join(work, "climb.gadti"), "w", encoding="utf-8") as f:
                f.write("val climb : ∀n. Integer n -> Int\n")

            def fake_export(cmd, path, res_arg, args_arg, work_arg):
                with open(path, "w", encoding="utf-8") as f:
                    f.write(read_text(any_renum))
                return "passes", "", True, 0.01

            def fake_solve(res_arg, prefix, *rest):
                res_arg[prefix + "spacer"] = "sat"

            res = {"program": "climb", "tier": "sprint", "answer_solves": "passes"}
            st = evaluate.horn_stats(inf)
            args = types.SimpleNamespace(infer_timeout=180, chc_timeout=60)
            with mock.patch.object(evaluate, "export_and_check_answer", side_effect=fake_export), \
                 mock.patch.object(evaluate, "solve", side_effect=fake_solve):
                evaluate.entry_any(res, "climb", st, inf, ["spacer"], [], work, args)
            self.assertEqual(res["entries_differ"], "no")

            # 2. A genuine root precondition change still compares unequal.
            inf_pre = write_smt(
                "inf_pre.smt2",
                "(assert (forall ((|i_n~2561| Int)) (=> (<= 0 |i_n~2561|) (|pre_climb| |i_n~2561|))))\n",
            )
            any_nopre = write_smt(
                "any_nopre.smt2",
                "(assert (forall ((|i_n~2562| Int)) (=> true (|pre_climb| |i_n~2562|))))\n",
            )
            self.assertNotEqual(evaluate.clauses_of(inf_pre), evaluate.clauses_of(any_nopre))

            # 3. Nested quantifiers, shadowing, unused binders, let, and collision with |_v0|.
            nested_a = write_smt(
                "nested_a.smt2",
                "(assert (forall ((x Int) (u Real) (y Int)) "
                "(let ((z (+ y |_v0|))) "
                "(exists ((x Int)) (and (= x z) (<= 0 y))))))\n",
            )
            nested_b = write_smt(
                "nested_b.smt2",
                "(assert (forall ((b Int) (a Int) (w Real)) "
                "(let ((t (+ b |_v0|))) "
                "(exists ((c Int)) (and (= c t) (<= 0 b))))))\n",
            )
            self.assertEqual(evaluate.clauses_of(nested_a), evaluate.clauses_of(nested_b))

            # Swapping bound-variable roles, changing a sort, or turning a free
            # symbol into a bound variable must compare unequal.
            role_a = write_smt("role_a.smt2", "(assert (forall ((x Int) (y Int)) (<= x y)))\n")
            role_b = write_smt("role_b.smt2", "(assert (forall ((x Int) (y Int)) (<= x x)))\n")
            sort_b = write_smt("sort_b.smt2", "(assert (forall ((x Real) (y Int)) (<= x y)))\n")
            free_a = write_smt("free_a.smt2", "(assert (forall ((x Int)) (= x |_v0|)))\n")
            free_b = write_smt("free_b.smt2", "(assert (forall ((y Int)) (= y |_v0|)))\n")
            bound_c = write_smt("bound_c.smt2", "(assert (forall ((x Int)) (= x x)))\n")
            self.assertNotEqual(evaluate.clauses_of(role_a), evaluate.clauses_of(role_b))
            self.assertNotEqual(evaluate.clauses_of(role_a), evaluate.clauses_of(sort_b))
            self.assertEqual(evaluate.clauses_of(free_a), evaluate.clauses_of(free_b))
            self.assertNotEqual(evaluate.clauses_of(free_a), evaluate.clauses_of(bound_c))

            # 4. Malformed SMT-LIB and non-symbol binders fail closed.
            bad_cases = [
                ("unclosed_paren.smt2", "(assert (forall ((x Int)) true)\n"),
                ("extra_paren.smt2", "(check-sat))\n"),
                ("unclosed_sym.smt2", "(assert |unclosed)\n"),
                ("unclosed_str.smt2", '(assert "unclosed)\n'),
                ("empty_binders.smt2", "(assert (forall () true))\n"),
                ("dup_binders.smt2", "(assert (forall ((x Int) (x Int)) (= x 0)))\n"),
                ("bad_binder.smt2", "(assert (forall ((x)) true))\n"),
                ("bad_arity.smt2", "(assert (forall ((x Int))))\n"),
                ("numeral_binder.smt2", "(assert (forall ((0 Int)) (= 0 0)))\n"),
                ("decimal_binder.smt2", "(assert (forall ((1.5 Real)) (= 1.5 1.5)))\n"),
                ("bv_binder.smt2", "(assert (forall ((#b01 (_ BitVec 2))) (= #b01 #b01)))\n"),
                ("keyword_binder.smt2", "(assert (forall ((:k Int)) (= :k 0)))\n"),
                ("string_binder.smt2", '(assert (forall (("s" Int)) (= "s" 0)))\n'),
                ("reserved_binder.smt2", "(assert (forall ((forall Int)) true))\n"),
                ("empty_quoted_binder.smt2", "(assert (forall ((|| Int)) true))\n"),
            ]
            for fname, text in bad_cases:
                with self.subTest(malformed=fname):
                    p = write_smt(fname, text)
                    with self.assertRaises(ValueError):
                        evaluate.clauses_of(p)

            # 5. A malformed assertion in an export that still satisfies
            #    horn_stats must be recorded on the row rather than aborting.
            bad_export = (
                ONE_RULE_HORN_HEADER
                + "; Entries (-horn_entry any): climb\n"
                + "(assert (forall ((x Int)) true)\n"
                + "(check-sat)\n"
            )

            def fake_bad_export(cmd, path, res_arg, args_arg, work_arg):
                with open(path, "w", encoding="utf-8") as f:
                    f.write(bad_export)
                return "passes", "", True, 0.01

            res_bad = {"program": "climb", "tier": "sprint", "answer_solves": "passes"}
            with mock.patch.object(evaluate, "export_and_check_answer", side_effect=fake_bad_export), \
                 mock.patch.object(evaluate, "solve", side_effect=fake_solve):
                evaluate.entry_any(res_bad, "climb", st, inf, ["spacer"], [], work, args)
            self.assertEqual(res_bad["entries_differ"], "")
            self.assertIn("clause comparison failed:", res_bad["any_export_note"])

    def test_entry_any_records_deep_clause_comparison_failure(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-clauses-deep-", dir=temp_parent()
        ) as work:
            header = ONE_RULE_HORN_HEADER
            horn = os.path.join(work, "deep.smt2")
            with open(horn, "w", encoding="utf-8") as f:
                f.write(header + "(assert true)\n(check-sat)\n")
            depth = sys.getrecursionlimit() + 1
            with open(os.path.join(work, "deep.any.smt2"), "w", encoding="utf-8") as f:
                f.write(header + "(assert " + "(not " * depth + "true"
                        + ")" * depth + ")\n(check-sat)\n")
            res = {}
            st = evaluate.horn_stats(horn)
            args = types.SimpleNamespace(infer_timeout=180)
            with mock.patch.object(evaluate, "run", return_value=(0, "", 0)), \
                 mock.patch.object(evaluate, "solve") as solve:
                evaluate.entry_any(res, "deep", st, horn, ["spacer"], [], work, args)
            self.assertEqual(res["any_export"], "ok")
            self.assertEqual(res["entries_differ"], "")
            self.assertIn("clause comparison failed: maximum recursion depth exceeded",
                          res["any_export_note"])
            solve.assert_called_once()

    def test_smt_alpha_normalize_seeded_property(self):
        """Seeded property test: _smt_alpha_normalize is invariant under
        consistent binder renaming (with shadowing, parallel let, unused
        binders, and _v0 collisions) and changes when a binder's role changes."""
        rng = random.Random(20261211)
        # Quoting leaves these simple symbols unchanged. Exercise different
        # spellings for a binder and for each of its references.
        free_pool = ["g0", "g1", "|LC_A|"]
        name_pool = ["a", "b", "c", "x", "y", "z", "|x_1|", "|y_2|"]
        sorts = ["Int", "Real", "Bool"]
        ops = ["+", "<=", "=", "and", "=>", "p"]

        def gen_expr(depth, env):
            # env maps bound variable name -> unique binder id
            if depth == 0 or (depth < 3 and rng.random() < 0.25):
                choices = list(env.keys()) + free_pool + ["0", "1"]
                return rng.choice(choices)
            kind = rng.choice(["forall", "exists", "let", "app", "app"])
            if kind in ("forall", "exists"):
                k = rng.randint(1, 3)
                names = rng.sample(name_pool, k)
                binders = [[n, rng.choice(sorts)] for n in names]
                inner_env = dict(env)
                for n in names:
                    inner_env[n] = object()
                return [kind, binders, gen_expr(depth - 1, inner_env)]
            if kind == "let":
                k = rng.randint(1, 3)
                names = rng.sample(name_pool, k)
                # Parallel let: every RHS sees the outer env.
                bindings = [[n, gen_expr(depth - 1, env)] for n in names]
                inner_env = dict(env)
                for n in names:
                    inner_env[n] = object()
                return ["let", bindings, gen_expr(depth - 1, inner_env)]
            arity = rng.randint(1, 3)
            return [rng.choice(ops)] + [gen_expr(depth - 1, env) for _ in range(arity)]

        fresh_counter = [0]

        def pick_fresh(used_free):
            while True:
                idx = fresh_counter[0]
                fresh_counter[0] += 1
                cand = f"r{idx}"
                if cand not in used_free:
                    return cand

        spelling_rng = random.Random(20261212)

        def maybe_quote(symbol):
            return f"|{symbol}|" if spelling_rng.getrandbits(1) else symbol

        def alpha_rename(expr, subst, used_free):
            if isinstance(expr, str):
                return maybe_quote(subst[expr]) if expr in subst else expr
            head = expr[0]
            if head in ("forall", "exists"):
                _, binders, body = expr
                new_subst = dict(subst)
                new_binders = []
                for name, sort in binders:
                    new_name = pick_fresh(used_free)
                    new_subst[name] = new_name
                    new_binders.append([maybe_quote(new_name), sort])
                # Quantifier binder order is normalized by first occurrence / sort.
                rng.shuffle(new_binders)
                return [head, new_binders, alpha_rename(body, new_subst, used_free)]
            if head == "let":
                _, bindings, body = expr
                new_subst = dict(subst)
                new_bindings = []
                for name, rhs in bindings:
                    new_rhs = alpha_rename(rhs, subst, used_free)
                    new_name = pick_fresh(used_free)
                    new_subst[name] = new_name
                    new_bindings.append([maybe_quote(new_name), new_rhs])
                return ["let", new_bindings, alpha_rename(body, new_subst, used_free)]
            return [alpha_rename(sub, subst, used_free) for sub in expr]

        def collect_free(expr, bound):
            if isinstance(expr, str):
                return set() if expr in bound else {expr}
            head = expr[0]
            if head in ("forall", "exists"):
                _, binders, body = expr
                return collect_free(body, bound | {n for n, _ in binders})
            if head == "let":
                _, bindings, body = expr
                out = set()
                for _, rhs in bindings:
                    out |= collect_free(rhs, bound)
                return out | collect_free(body, bound | {n for n, _ in bindings})
            out = set()
            for sub in expr:
                out |= collect_free(sub, bound)
            return out

        def mutate_binder_role(expr, env, occ_counts):
            """Yield expressions where one binder role genuinely changes (never
            an alpha-equivalent swap with an unused same-sort sibling)."""
            if isinstance(expr, str):
                if expr in env:
                    my_scope, my_sort = env[expr]
                    for alt in sorted(env):
                        if alt == expr:
                            continue
                        alt_scope, alt_sort = env[alt]
                        # Replacing a bound variable with one from a different
                        # binder block, a different sort, or another used
                        # variable in the same block genuinely changes roles.
                        if (
                            alt_scope != my_scope
                            or alt_sort != my_sort
                            or occ_counts.get((alt_scope, alt), 0) > 0
                        ):
                            yield alt
                            break
                    yield "free_sentinel"
                return
            head = expr[0]
            if head in ("forall", "exists"):
                _, binders, body = expr
                flipped = "exists" if head == "forall" else "forall"
                yield [flipped, binders, body]
                scope_id = object()
                inner_env = dict(env)
                for n, sort in binders:
                    inner_env[n] = (scope_id, sort)
                inner_occ = dict(occ_counts)
                # Count free occurrences of this block's binders in body.
                def count_uses(node, shadowed):
                    if isinstance(node, str):
                        if node not in shadowed and node in {n for n, _ in binders}:
                            inner_occ[(scope_id, node)] = inner_occ.get((scope_id, node), 0) + 1
                        return
                    h = node[0]
                    if h in ("forall", "exists"):
                        count_uses(node[2], shadowed | {n for n, _ in node[1]})
                    elif h == "let":
                        for _, rhs in node[1]:
                            count_uses(rhs, shadowed)
                        count_uses(node[2], shadowed | {n for n, _ in node[1]})
                    else:
                        for sub in node:
                            count_uses(sub, shadowed)

                count_uses(body, set())
                for body2 in mutate_binder_role(body, inner_env, inner_occ):
                    yield [head, binders, body2]
                return
            if head == "let":
                _, bindings, body = expr
                for i, (n, rhs) in enumerate(bindings):
                    for rhs2 in mutate_binder_role(rhs, env, occ_counts):
                        yield ["let", bindings[:i] + [[n, rhs2]] + bindings[i + 1:], body]
                scope_id = object()
                inner_env = dict(env)
                for idx, (n, _) in enumerate(bindings):
                    # Each let binding has a distinct positional role (even if RHS matches).
                    inner_env[n] = (scope_id, ("let", idx))
                for body2 in mutate_binder_role(body, inner_env, occ_counts):
                    yield ["let", bindings, body2]
                return
            for i in range(1, len(expr)):
                for sub2 in mutate_binder_role(expr[i], env, occ_counts):
                    yield expr[:i] + [sub2] + expr[i + 1:]

        checked_role_changes = 0
        for trial in range(100):
            expr = gen_expr(4, {})
            norm = evaluate._smt_alpha_normalize(expr)
            free_syms = collect_free(expr, set())
            renamed = alpha_rename(expr, {}, free_syms)
            self.assertEqual(
                norm,
                evaluate._smt_alpha_normalize(renamed),
                f"trial {trial}: alpha renaming changed normal form",
            )
            for mutated in list(mutate_binder_role(expr, {}, {}))[:4]:
                self.assertNotEqual(
                    norm,
                    evaluate._smt_alpha_normalize(mutated),
                    f"trial {trial}: role mutation kept identical normal form",
                )
                checked_role_changes += 1
        self.assertGreater(checked_role_changes, 150)

        # Parallel let: a binding's RHS refers to the outer binder, not an
        # earlier binding of the same let.
        par_a = ["forall", [["x", "Int"]], ["let", [["x", ["+", "x", "1"]], ["y", "x"]], ["+", "x", "y"]]]
        par_b = ["forall", [["u", "Int"]], ["let", [["v", ["+", "u", "1"]], ["w", "u"]], ["+", "v", "w"]]]
        seq_c = ["forall", [["u", "Int"]], ["let", [["v", ["+", "u", "1"]]], ["let", [["w", "v"]], ["+", "v", "w"]]]]
        self.assertEqual(evaluate._smt_alpha_normalize(par_a), evaluate._smt_alpha_normalize(par_b))
        self.assertNotEqual(evaluate._smt_alpha_normalize(par_a), evaluate._smt_alpha_normalize(seq_c))

        # Canonical-name collision: free `_v0` and free `|_v0|` denote the same
        # SMT-LIB symbol `_v0`, so the fresh binder chosen by `_smt_alpha_normalize`
        # must denote a distinct symbol after stripping SMT-LIB `|...|` quoting.
        def unquote_smt(sym):
            return sym[1:-1] if len(sym) >= 2 and sym[0] == "|" and sym[-1] == "|" else sym

        for free_v0 in ("_v0", "|_v0|"):
            expr_a = ["forall", [["x", "Int"]], ["=", "x", free_v0]]
            expr_b = ["forall", [["y", "Int"]], ["=", "y", free_v0]]
            norm_a = evaluate._smt_alpha_normalize(expr_a)
            norm_b = evaluate._smt_alpha_normalize(expr_b)
            self.assertEqual(norm_a, norm_b)
            parsed = evaluate._smt_parse_sexps(norm_a)
            self.assertEqual(len(parsed), 1)
            head, binders, body = parsed[0]
            self.assertEqual(head, "forall")
            self.assertEqual(len(binders), 1)
            bound_raw = binders[0][0]
            self.assertEqual(body, ["=", bound_raw, free_v0])
            self.assertNotEqual(
                unquote_smt(bound_raw),
                unquote_smt(free_v0),
                f"fresh binder {bound_raw!r} captured free {free_v0!r}",
            )

    def test_smt_quoted_and_bare_binders(self):
        def norm(text):
            sexps = evaluate._smt_parse_sexps(text)
            self.assertEqual(len(sexps), 1)
            return evaluate._smt_alpha_normalize(sexps[0])

        # 1. Bare and quoted simple symbols resolve to the same binder in both
        #    directions across forall, exists, and let.
        for head, canonical in (
            ("forall", "(forall ((|_v0| Int)) (= |_v0| 0))"),
            ("exists", "(exists ((|_v0| Int)) (= |_v0| 0))"),
        ):
            for text in (
                f"({head} ((x Int)) (= x 0))",
                f"({head} ((x Int)) (= |x| 0))",
                f"({head} ((|x| Int)) (= x 0))",
                f"({head} ((|x| Int)) (= |x| 0))",
                f"({head} ((i_n~2561 Int)) (= |i_n~2561| 0))",
                f"({head} ((|i_n~2561| Int)) (= i_n~2561 0))",
                f"({head} ((|_v0| Int)) (= _v0 0))",
                f"({head} ((_v0 Int)) (= |_v0| 0))",
            ):
                with self.subTest(form=text):
                    self.assertEqual(norm(text), canonical)

        let_canonical = "(let ((|_v0| 1)) (= |_v0| 0))"
        for text in (
            "(let ((x 1)) (= x 0))",
            "(let ((x 1)) (= |x| 0))",
            "(let ((|x| 1)) (= x 0))",
            "(let ((|x| 1)) (= |x| 0))",
        ):
            with self.subTest(form=text):
                self.assertEqual(norm(text), let_canonical)

        # Binder ordering uses first occurrence across spellings.
        self.assertEqual(
            norm("(forall ((x Int) (|y| Int)) (= |y| |x|))"),
            norm("(forall ((a Int) (b Int)) (= a b))"),
        )

        # 2. Shadowing, restoration, and parallel let across spellings.
        self.assertEqual(
            norm("(forall ((x Int)) (and (forall ((|x| Int)) (= x |x|)) (= |x| 0)))"),
            norm("(forall ((a Int)) (and (forall ((b Int)) (= b b)) (= a 0)))"),
        )
        self.assertEqual(
            norm("(forall ((|x| Int)) (and (exists ((x Int)) (= |x| x)) (= x 0)))"),
            norm("(forall ((a Int)) (and (exists ((b Int)) (= b b)) (= a 0)))"),
        )
        self.assertEqual(
            norm("(forall ((|x| Int)) (let ((x (+ x 1)) (|y| |x|)) (+ |x| y)))"),
            norm("(forall ((a Int)) (let ((b (+ a 1)) (c a)) (+ b c)))"),
        )

        # 3. Duplicate binders across bare and quoted spellings fail closed.
        for dup in (
            "(forall ((x Int) (|x| Int)) (= x 0))",
            "(forall ((|x| Int) (x Int)) (= x 0))",
            "(exists ((x Int) (|x| Int)) (= x 0))",
            "(let ((x 1) (|x| 2)) x)",
            "(let ((|x| 1) (x 2)) |x|)",
        ):
            with self.subTest(duplicate=dup):
                with self.assertRaisesRegex(ValueError, "duplicate SMT-LIB"):
                    norm(dup)

        # 4. Non-simple quoted symbols stay distinct from numerals, decimals,
        #    bitvectors, keywords, strings, reserved words, and simple symbols.
        untouched_cases = [
            ("(forall ((|0| Int)) (= |0| 0))", "(forall ((|_v0| Int)) (= |_v0| 0))"),
            ("(forall ((|1.5| Real)) (= |1.5| 1.5))", "(forall ((|_v0| Real)) (= |_v0| 1.5))"),
            ("(forall ((|#b01| (_ BitVec 2))) (= |#b01| #b01))",
             "(forall ((|_v0| (_ BitVec 2))) (= |_v0| #b01))"),
            ("(forall ((|:k| Int)) (f |:k| :k))", "(forall ((|_v0| Int)) (f |_v0| :k))"),
            ('(forall ((|"s"| String)) (= |"s"| "s"))',
             '(forall ((|_v0| String)) (= |_v0| "s"))'),
            ("(forall ((|forall| Int)) (forall ((x Int)) (= |forall| |x|)))",
             "(forall ((|_v0| Int)) (forall ((|_v1| Int)) (= |_v0| |_v1|)))"),
            ("(forall ((|let| Int)) (let ((x |let|)) (= |x| |let|)))",
             "(forall ((|_v0| Int)) (let ((|_v1| |_v0|)) (= |_v1| |_v0|)))"),
            ("(forall ((|forall| Int)) (f |forall| forall))",
             "(forall ((|_v0| Int)) (f |_v0| forall))"),
            ("(forall ((|a b| Int)) (= |a b| a))", "(forall ((|_v0| Int)) (= |_v0| a))"),
            ("(forall ((|i#1| Int)) (= |i#1| |i#2|))",
             "(forall ((|_v0| Int)) (= |_v0| |i#2|))"),
            ("(forall ((|x\n| Int)) (= |x\n| x))", "(forall ((|_v0| Int)) (= |_v0| x))"),
            ("(forall ((x Int)) (= x |x\n|))", "(forall ((|_v0| Int)) (= |_v0| |x\n|))"),
            ("(forall ((x Int) (|x\n| Int)) (= |x| |x\n|))",
             "(forall ((|_v0| Int) (|_v1| Int)) (= |_v0| |_v1|))"),
        ]
        for text, expected in untouched_cases:
            with self.subTest(untouched=text):
                self.assertEqual(norm(text), expected)

        # Bare token with trailing newline is not a valid simple symbol binder.
        with self.assertRaisesRegex(ValueError, "malformed SMT-LIB forall binder"):
            evaluate._smt_alpha_normalize(["forall", [["x\n", "Int"]], ["=", "x\n", "0"]])

        # 5. Printed free symbols and sort symbols keep their original spelling,
        #    while free `_v0` / `|_v0|` in sorts still blocks `|_v0|` reuse.
        self.assertEqual(
            norm("(forall ((x Int)) (= |x| |y|))"),
            "(forall ((|_v0| Int)) (= |_v0| |y|))",
        )
        self.assertEqual(
            norm("(forall ((|x| Int)) (= x y))"),
            "(forall ((|_v0| Int)) (= |_v0| y))",
        )
        self.assertNotEqual(
            norm("(forall ((x Int)) (= |x| |y|))"),
            norm("(forall ((x Int)) (= x y))"),
        )
        self.assertEqual(
            norm("(forall ((x |_v0|)) (= |x| 0))"),
            "(forall ((|_v1| |_v0|)) (= |_v1| 0))",
        )
        self.assertEqual(
            norm("(forall ((|x| _v0)) (= x 0))"),
            "(forall ((|_v1| _v0)) (= |_v1| 0))",
        )
        # Sort operand of `(as ident sort)` is never captured by a term binder,
        # and still reserves its symbol against fresh binder generation.
        self.assertEqual(
            norm("(forall ((S Int)) (= (as c |S|) c))"),
            "(forall ((|_v0| Int)) (= (as c |S|) c))",
        )
        self.assertEqual(
            norm("(forall ((|S| Int)) (= (as c S) c))"),
            "(forall ((|_v0| Int)) (= (as c S) c))",
        )
        self.assertEqual(
            norm("(forall ((x Int)) (= (as c |_v0|) c))"),
            "(forall ((|_v1| Int)) (= (as c |_v0|) c))",
        )

        # 6. File-level clauses_of agrees when binder and body quoting differ.
        with tempfile.TemporaryDirectory(
            prefix="invargent-clauses-quote-", dir=temp_parent()
        ) as work:
            bare_file = os.path.join(work, "bare.smt2")
            mixed_file = os.path.join(work, "mixed.smt2")
            with open(bare_file, "w", encoding="utf-8") as f:
                f.write("(assert (forall ((x Int) (y Int)) (=> (<= x y) (|pre_f| x y))))\n")
            with open(mixed_file, "w", encoding="utf-8") as f:
                f.write("(assert (forall ((|x| Int) (y Int)) (=> (<= x |y|) (|pre_f| |x| y))))\n")
            self.assertEqual(evaluate.clauses_of(bare_file), evaluate.clauses_of(mixed_file))

    def test_entry_any_live_unconstrained_root_no_change(self):
        # capped_climb has an unconstrained root whose two exports differ only
        # in fresh binder numbers (#314).
        with tempfile.TemporaryDirectory(
            prefix="invargent-entry-any-unconstrained-", dir=temp_parent()
        ) as out:
            proc = run_evaluate([
                "--no-build", "--entry", "any", "--jobs", "1",
                "--solvers", "spacer",
                "--out", out,
                "capped_climb",
            ])
            self.assertEqual(proc.returncode, 0, proc.stderr)
            csv_path = os.path.join(out, "entry_any.csv")
            header, _, csv_rows = evaluate.read_csv_with_header(csv_path)
            meta = evaluate.parse_header_meta(header)
            self.assertEqual(meta.get("clause_comparison"), "alpha-normalized")
            rows = {r["program"]: r for r in csv_rows}
            self.assertEqual(rows["capped_climb"]["root_preconditions"], "")
            self.assertEqual(rows["capped_climb"]["entries_differ"], "no")
            md = read_text(os.path.join(out, "entry_any.md"))
            self.assertIn("- clause_comparison: alpha-normalized", md)
            self.assertIn("| tier | problems | entry clauses change |", md)
            self.assertIn("| sprint | 1 | 0 |", md)
            # Re-rendering from CSV preserves the "entry clauses change" report.
            os.unlink(os.path.join(out, "entry_any.md"))
            env = dict(os.environ, PATH=out)
            rerender = run_evaluate(["--entry-any-render", "--out", out], env=env)
            self.assertEqual(rerender.returncode, 0, rerender.stderr)
            self.assertEqual(read_text(os.path.join(out, "entry_any.md")), md)


class ManifestTagsTest(unittest.TestCase):
    def test_live_manifest_tags_and_separate_precondition(self):
        rows = evaluate.load_programs()
        by_name = {r[0]: r for r in rows}
        self.assertIn("separate_precondition", by_name)
        self.assertEqual(by_name["separate_precondition"][1], "sprint")
        self.assertEqual(by_name["separate_precondition"][3], "")
        actual_cyclic = {
            r[0] for r in rows
            if "cyclic" in evaluate.parse_tags(r[3], program=r[0])
        }
        self.assertTrue(actual_cyclic, "expected at least one cyclic manifest row")
        proc = subprocess.run(
            [CHECK_CYCLIC_EXE, os.path.join(ROOT, "bench", "programs.tsv"), evaluate.EXAMPLES],
            cwd=ROOT,
            capture_output=True,
            text=True,
            timeout=60,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)

    def test_planted_untagged_and_spurious_cyclic_rows_fail_closed(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-cyclic-tags-", dir=temp_parent()
        ) as scratch:
            examples_dir = os.path.join(scratch, "examples")
            os.makedirs(examples_dir)
            fixtures = {
                "written_cycle": (
                    "datatype Scale : num\n"
                    "datacons Grow : ∀z[z≤0]. Scale (2 z+1) ⟶ Scale z\n"
                    "let rec forever : ∀z[z≤-1]. Scale z = Grow forever\n"
                ),
                "inferred_cycle": (
                    "datatype Scale : num\n"
                    "datacons Grow : ∀z[z≤0]. Scale (2 z+1) ⟶ Scale z\n"
                    "let rec forever = Grow forever\n"
                ),
                "unguarded_cycle": (
                    "datatype Tower : int\n"
                    "datacons Floor : Tower 0\n"
                    "datacons Step : ∀n. Tower n ⟶ Tower (n+1)\n"
                    "let rec spiral = Step spiral\n"
                ),
                "acyclic": "let id x = x\n",
                "broken": "let rec =\n",
                "liquid_quicksort": "let f a i = Array.get a i\n",
            }
            for name, src in fixtures.items():
                with open(
                    os.path.join(examples_dir, name + ".gadt"),
                    "w",
                    encoding="utf-8",
                ) as f:
                    f.write(src)

            tsv = os.path.join(scratch, "programs.tsv")

            def run_check(content):
                with open(tsv, "w", encoding="utf-8") as f:
                    f.write(content)
                return subprocess.run(
                    [CHECK_CYCLIC_EXE, tsv, examples_dir],
                    cwd=ROOT,
                    capture_output=True,
                    text=True,
                    timeout=30,
                )

            ok_manifest = (
                "# comment\n"
                "written_cycle\tsprint\t\tcyclic\t\n"
                "inferred_cycle\tsprint\t\tcyclic\t\n"
                "unguarded_cycle\tsprint\t\t\t\n"
                "acyclic\tsprint\t\t\t\n"
                "liquid_quicksort\tdsolve\t\t\t\n"
            )
            ok = run_check(ok_manifest)
            self.assertEqual(ok.returncode, 0, ok.stderr)

            bad_cases = [
                (
                    "untagged written direct cycle",
                    "written_cycle\tsprint\t\t\t\n",
                    'written_cycle: direct constructor cycle is missing the "cyclic" tag',
                ),
                (
                    "untagged inferred direct cycle",
                    "inferred_cycle\tsprint\t\t\t\n",
                    'inferred_cycle: direct constructor cycle is missing the "cyclic" tag',
                ),
                (
                    "spurious cyclic tag on acyclic fixture",
                    "acyclic\tsprint\t\tcyclic\t\n",
                    'acyclic: tagged "cyclic" but has no direct constructor cycle',
                ),
                (
                    "spurious cyclic tag on unguarded cycle",
                    "unguarded_cycle\tsprint\t\tcyclic\t\n",
                    'unguarded_cycle: tagged "cyclic" but has no direct constructor cycle',
                ),
                (
                    "spurious cyclic tag on allowlisted unparseable fixture",
                    "liquid_quicksort\tdsolve\t\tcyclic\t\n",
                    "liquid_quicksort: failed to parse fixture",
                ),
                (
                    "missing fixture",
                    "missing_prog\tsprint\t\t\t\n",
                    "missing_prog: missing fixture",
                ),
                (
                    "unparseable non-allowlisted fixture",
                    "broken\tsprint\t\t\t\n",
                    "broken: failed to parse fixture",
                ),
                (
                    "empty manifest",
                    "# comment only\n",
                    "manifest has no program rows",
                ),
            ]
            for label, content, expected_err in bad_cases:
                with self.subTest(label=label):
                    res = run_check(content)
                    self.assertNotEqual(res.returncode, 0, label)
                    self.assertIn(expected_err, res.stderr, label)

    def test_untagged_written_direct_cycle_reaches_cycle_written_for_no_cycles(self):
        source_bytes, _ = evaluate.read_fixture("fixed_orbit")
        untagged_row = ["planted_written_cycle", "sprint", "-full_annot", "", ""]
        args = types.SimpleNamespace(infer_timeout=180, compiler=None, keep=False)
        base = evaluate.infer_alone(untagged_row, args, [], source_bytes)
        self.assertEqual(base["verdict"], "accepts")
        self.assertIn("cycle_written", base["reached"])
        self.assertTrue(evaluate.needs_no_cycles(untagged_row, base["reached"]))
        off_switch = evaluate.infer_alone(untagged_row, args, ["cycle_written"], source_bytes)
        self.assertEqual(off_switch["verdict"], "rejects")
        off_plugin = evaluate.infer_alone(untagged_row, args, ["no_cycles"], source_bytes)
        self.assertEqual(off_plugin["verdict"], "rejects")

    def test_reached_only_unit_runs_default_pass_only_and_formats_rows(self):
        rows = [
            ["prog_accept_reached", "sprint", " -full_annot ", "cyclic", ""],
            ["prog_accept_plain", "dsolve", "", "", ""],
            ["prog_reject", "gadt", "", "", ""],
            ["prog_timeout", "sprint", "", "", ""],
        ]
        outcomes = {
            "prog_accept_reached": {
                "verdict": "accepts",
                "time": 0.12,
                "signature": "val f : Int -> Int",
                "reached": ["guard_erasure", "cycle_written"],
                "detail": "",
            },
            "prog_accept_plain": {
                "verdict": "accepts",
                "time": 0.03,
                "signature": "val g : Bool",
                "reached": [],
                "detail": "",
            },
            "prog_reject": {
                "verdict": "rejects",
                "time": 0.45,
                "signature": None,
                "reached": ["guard_erasure"],
                "detail": "No answer in num",
            },
            "prog_timeout": {
                "verdict": "timeout",
                "time": 180.0,
                "signature": None,
                "reached": None,
                "detail": "",
            },
        }
        calls = []

        def fake_infer_alone(row, args, disable, source_bytes):
            calls.append((row[0], list(disable)))
            return dict(outcomes[row[0]])

        with tempfile.TemporaryDirectory(
            prefix="invargent-reached-unit-", dir=temp_parent()
        ) as out:
            args = types.SimpleNamespace(infer_timeout=180, jobs=2, out=out, compiler=None, keep=False)
            tc = [
                "date: 2026-12-09T00:00:00",
                "invargent: deadbeef",
                "compiler_sha256: " + "a" * 64,
                "ocaml: 5.5.1",
                "z3: Z3 version 5.4.1 - 64 bit",
                "box: test-box",
                "machine: test",
            ]
            stderr_buf = io.StringIO()
            with mock.patch.object(
                evaluate, "strategies",
                return_value=["guard_erasure", "fixed_for_retry", "cycle_written"],
            ), mock.patch.object(
                evaluate, "read_fixture",
                side_effect=lambda name: (name.encode("utf-8"), "h_" + name),
            ), mock.patch.object(
                evaluate, "infer_alone", side_effect=fake_infer_alone,
            ), contextlib.redirect_stderr(stderr_buf):
                evaluate.reached_only(rows, args, tc)

            # Exactly one default run per program; no -disable or -no_cycles runs.
            self.assertCountEqual(calls, [(row[0], []) for row in rows])
            self.assertEqual(os.listdir(out), ["reached.csv"])

            csv_path = os.path.join(out, "reached.csv")
            header, fields, records = evaluate.read_csv_with_header(csv_path, strict=True)
            self.assertEqual(
                fields,
                ["program", "tier", "verdict", "time", "reached",
                 "signature_sha256", "detail", "flags", "fixture_sha256", "tags"],
            )
            meta = evaluate.parse_header_meta(header)
            self.assertEqual(meta["ablation_flags"], " ".join(evaluate.ABLATION_FLAGS))
            self.assertEqual(meta["strategies"], "guard_erasure, fixed_for_retry, cycle_written")
            self.assertEqual(meta["limit"], "InvarGenT 180 s per run, 2 runs in parallel")
            self.assertTrue(any(l.startswith("load average (1 min): ") for l in header))
            self.assertTrue(
                any(" ".join(evaluate.ABLATION_FLAGS) in l and l.startswith("InvarGenT runs alone")
                    for l in header)
            )

            self.assertEqual([r["program"] for r in records], [row[0] for row in rows])
            by_name = {r["program"]: r for r in records}
            self.assertEqual(by_name["prog_accept_reached"]["verdict"], "accepts")
            self.assertEqual(by_name["prog_accept_reached"]["reached"], "cycle_written,guard_erasure")
            self.assertEqual(
                by_name["prog_accept_reached"]["signature_sha256"],
                evaluate.signature_sha256("val f : Int -> Int"),
            )
            self.assertEqual(by_name["prog_accept_reached"]["flags"], "-full_annot")
            self.assertEqual(by_name["prog_accept_reached"]["tags"], "cyclic")
            self.assertEqual(by_name["prog_accept_reached"]["fixture_sha256"], "h_prog_accept_reached")

            self.assertEqual(by_name["prog_accept_plain"]["reached"], "")
            self.assertEqual(
                by_name["prog_accept_plain"]["signature_sha256"],
                evaluate.signature_sha256("val g : Bool"),
            )
            self.assertEqual(by_name["prog_reject"]["verdict"], "rejects")
            self.assertEqual(by_name["prog_reject"]["reached"], "guard_erasure")
            self.assertEqual(by_name["prog_reject"]["signature_sha256"], "")
            self.assertEqual(by_name["prog_reject"]["detail"], "No answer in num")
            self.assertEqual(by_name["prog_timeout"]["verdict"], "timeout")
            self.assertEqual(by_name["prog_timeout"]["reached"], "unknown")
            self.assertEqual(by_name["prog_timeout"]["signature_sha256"], "")

            stderr = stderr_buf.getvalue()
            self.assertIn("Reached counts (4 programs, 1 unknown):", stderr)
            self.assertRegex(stderr, r"guard_erasure\s+2")
            self.assertRegex(stderr, r"cycle_written\s+1")
            self.assertNotIn("  fixed_for_retry", stderr)
            self.assertIn(f"Wrote {csv_path}", stderr)

    def test_reached_only_cli_matches_infer_alone_and_compares(self):
        selected = ["broader_guard", "fixed_orbit", "separate_precondition"]
        by_name_manifest = {row[0]: row for row in evaluate.load_programs()}
        direct_args = types.SimpleNamespace(infer_timeout=180, compiler=None, keep=False)
        direct = {}
        for prog in selected:
            src, _ = evaluate.read_fixture(prog)
            direct[prog] = evaluate.infer_alone(by_name_manifest[prog], direct_args, [], src)

        with tempfile.TemporaryDirectory(
            prefix="invargent-reached-cli-", dir=temp_parent()
        ) as scratch:
            # Verify --reached-only does not invoke CHC solvers even when listed.
            fake_bin = os.path.join(scratch, "bin")
            os.makedirs(fake_bin)
            trap = os.path.join(scratch, "golem-called")
            golem = os.path.join(fake_bin, "golem")
            with open(golem, "w", encoding="utf-8") as f:
                f.write(f"#!{sys.executable}\nopen({trap!r}, 'w').close()\n")
            os.chmod(golem, 0o755)
            env = dict(os.environ, PATH=fake_bin + os.pathsep + os.environ.get("PATH", ""))

            out1 = os.path.join(scratch, "run1")
            proc1 = run_evaluate(
                ["--no-build", "--reached-only", "--tier", "sprint",
                 "--jobs", "2", "--solvers", "golem", "--out", out1] + selected,
                env=env,
            )
            self.assertEqual(proc1.returncode, 0, proc1.stderr)
            self.assertFalse(os.path.exists(trap))
            self.assertEqual(os.listdir(out1), ["reached.csv"])

            csv1 = os.path.join(out1, "reached.csv")
            _, _, rows1 = evaluate.read_csv_with_header(csv1, strict=True)
            self.assertEqual(
                [r["program"] for r in rows1],
                [row[0] for row in evaluate.load_programs() if row[0] in selected],
            )
            by_prog = {r["program"]: r for r in rows1}
            for prog in selected:
                d = direct[prog]
                r = by_prog[prog]
                self.assertEqual(r["verdict"], d["verdict"], prog)
                expected_reached = (
                    "unknown" if d["reached"] is None
                    else ",".join(sorted(set(d["reached"])))
                )
                self.assertEqual(r["reached"], expected_reached, prog)
                self.assertEqual(
                    r["signature_sha256"], evaluate.signature_sha256(d["signature"]), prog
                )
                self.assertEqual(r["fixture_sha256"], evaluate.fixture_sha256(prog), prog)
            self.assertIn("cycle_written", by_prog["fixed_orbit"]["reached"].split(","))
            self.assertEqual(by_prog["fixed_orbit"]["tags"], "cyclic")
            self.assertIn("Reached counts (3 programs):", proc1.stderr)
            self.assertRegex(proc1.stderr, r"cycle_written\s+1")

            # A second run compares cleanly via bench/compare.py.
            out2 = os.path.join(scratch, "run2")
            proc2 = run_evaluate(
                ["--no-build", "--reached-only", "--tier", "sprint",
                 "--jobs", "2", "--out", out2] + selected,
            )
            self.assertEqual(proc2.returncode, 0, proc2.stderr)
            csv2 = os.path.join(out2, "reached.csv")
            same = run_compare(csv1, csv2)
            self.assertEqual(same.returncode, 0, same.stderr)
            self.assertIn("Paired rows: 3. Unpaired rows: 0.", same.stdout)
            self.assertRegex(same.stdout, r"Only timings changed\.|No row differences\.")

            # Changing reached, verdict, or signature_sha256 surfaces in compare.py.
            hdr, fnames, recs = evaluate.read_csv_with_header(csv2, strict=True)
            mutated = os.path.join(scratch, "mutated.csv")
            with open(mutated, "w", encoding="utf-8", newline="") as f:
                for line in hdr:
                    f.write("# " + line + "\n")
                w = csv.DictWriter(f, fieldnames=fnames)
                w.writeheader()
                for rec in recs:
                    rec = dict(rec)
                    if rec["program"] == "fixed_orbit":
                        rec["reached"] = "guard_erasure"
                        rec["signature_sha256"] = "0" * 64
                    elif rec["program"] == "broader_guard":
                        rec["verdict"] = "rejects"
                    w.writerow(rec)
            diff = run_compare(csv1, mutated)
            self.assertEqual(diff.returncode, 0, diff.stderr)
            self.assertIn("field changed: reached", diff.stdout)
            self.assertIn("field changed: signature_sha256", diff.stdout)
            self.assertIn("verdict changed: verdict ('accepts' -> 'rejects')", diff.stdout)
            self.assertNotIn("Only timings changed.", diff.stdout)

    def test_reached_only_rejects_conflicting_modes(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-reached-conflicts-", dir=temp_parent()
        ) as scratch:
            cases = [
                ("with_ablation", ["--reached-only", "--ablation", "broader_guard"],
                 "--reached-only cannot be combined with ablation or entry comparison"),
                ("with_ablation_full", ["--reached-only", "--ablation-full", "broader_guard"],
                 "--reached-only cannot be combined with ablation or entry comparison"),
                ("with_recheck", ["--reached-only", "--recheck"],
                 "--reached-only cannot be combined with ablation or entry comparison"),
                ("with_ablation_render", ["--reached-only", "--ablation-render"],
                 "--reached-only cannot be combined with ablation or entry comparison"),
                ("with_export_only", ["--reached-only", "--export-only", "broader_guard"],
                 "--export-only cannot be combined with ablation, reached-only, or entry comparison"),
                ("with_entry_any", ["--reached-only", "--entry", "any", "broader_guard"],
                 "--reached-only cannot be combined with ablation or entry comparison"),
                ("with_entry_any_render", ["--reached-only", "--entry-any-render"],
                 "--reached-only cannot be combined with ablation or entry comparison"),
                ("with_check_timeout", ["--reached-only", "--check-timeout", "1000", "broader_guard"],
                 "--check-timeout cannot be used with ablation, reached-only, or render modes"),
            ]
            for label, extra_args, expected_err in cases:
                with self.subTest(label=label):
                    out = os.path.join(scratch, label)
                    proc = run_evaluate(["--out", out] + extra_args)
                    self.assertNotEqual(proc.returncode, 0, label)
                    self.assertIn(expected_err, proc.stderr, label)
                    self.assertFalse(os.path.exists(out), label)

    def test_malformed_manifest_rows_and_tags_fail_closed(self):
        bad_manifests = [
            ("four columns", "a\tsprint\t\t\n"),
            ("six columns", "a\tsprint\t\t\t\t\n"),
            ("empty program", "\tsprint\t\t\t\n"),
            ("unknown tag", "a\tsprint\t\tbogus\t\n"),
            ("duplicate tag", "a\tsprint\t\tcyclic,cyclic\t\n"),
            ("trailing comma", "a\tsprint\t\tcyclic,\t\n"),
            ("padded tag", "a\tsprint\t\t cyclic\t\n"),
        ]
        with tempfile.TemporaryDirectory(
            prefix="invargent-manifest-neg-", dir=temp_parent()
        ) as scratch:
            for label, content in bad_manifests:
                with self.subTest(label=label):
                    path = os.path.join(scratch, label.replace(" ", "_") + ".tsv")
                    with open(path, "w", encoding="utf-8") as f:
                        f.write(content)
                    with self.assertRaises(ValueError):
                        evaluate.load_programs(path)

    def test_ablation_variant_flags(self):
        self.assertEqual(evaluate.ablation_variant_flags([]), [])
        self.assertEqual(evaluate.ablation_variant_flags(["no_cycles"]), ["-no_cycles"])
        self.assertEqual(
            evaluate.ablation_variant_flags(["export_precondition"]),
            ["-disable", "export_precondition"],
        )
        self.assertEqual(evaluate.ablation_variant_flags(["all"]), ["-disable", "all"])
        with self.assertRaises(ValueError):
            evaluate.ablation_variant_flags(["no_cycles", "all"])


class SeparatePreconditionAndNoCyclesTest(unittest.TestCase):
    def test_ablation_covers_separate_precondition_and_written_cycles(self):
        selected = [
            "separate_precondition",
            "fixed_orbit",
            "folded_cyclic_value",
            "broader_guard",
        ]
        with tempfile.TemporaryDirectory(
            prefix="invargent-sep-cycles-", dir=temp_parent()
        ) as out:
            proc = run_evaluate([
                "--no-build", "--ablation", "--jobs", "2", "--out", out,
            ] + selected)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            csv_path = os.path.join(out, "ablation.csv")
            md_path = os.path.join(out, "ablation.md")
            _, _, rows = evaluate.read_csv_with_header(csv_path)
            by_key = {(r["program"], r["strategy"]): r for r in rows}

            # Since #181, separate_precondition passes on the first attempt without
            # needing any strategy switch, and the separate_precondition strategy
            # has been removed (#348).
            sep_base = by_key[("separate_precondition", "none")]
            self.assertEqual(sep_base["outcome"], "accepts")
            self.assertNotIn("separate_precondition", sep_base["detail"])
            self.assertNotIn(("separate_precondition", "separate_precondition"), by_key)
            self.assertEqual(by_key[("separate_precondition", "all")]["outcome"], "same")
            self.assertNotIn(("separate_precondition", "no_cycles"), by_key)
            self.assertNotIn(("broader_guard", "no_cycles"), by_key)

            # Written direct cycles reach cycle_written, so they reject under
            # -disable cycle_written, -disable all, and -no_cycles.
            for prog in ("fixed_orbit", "folded_cyclic_value"):
                base = by_key[(prog, "none")]
                self.assertEqual(base["outcome"], "accepts", prog)
                self.assertIn("cycle_written", base["detail"], prog)
                self.assertEqual(by_key[(prog, "cycle_written")]["outcome"], "rejects", prog)
                self.assertEqual(by_key[(prog, "all")]["outcome"], "rejects", prog)
                self.assertEqual(by_key[(prog, "no_cycles")]["outcome"], "rejects", prog)

            md = read_text(md_path)
            self.assertNotIn("| separate_precondition |", md)
            self.assertIn(
                "| cycle_written | cyclic value: replay a written scheme on a direct "
                "constructor cycle (Cycles.written_cycle) | 2 | 2 | "
                "fixed_orbit (rejects), folded_cyclic_value (rejects) |",
                md,
            )
            self.assertIn(
                "| no_cycles | disable the Cycles plugin (-no_cycles) | 2 | 2 | "
                "fixed_orbit (rejects), folded_cyclic_value (rejects) |",
                md,
            )
            self.assertIn("| fixed_orbit | sprint | accepts |", md)
            self.assertIn("| folded_cyclic_value | sprint | accepts |", md)

            # --ablation-render reproduces ablation.md identically.
            os.unlink(md_path)
            render = run_evaluate(["--no-build", "--ablation-render", "--out", out])
            self.assertEqual(render.returncode, 0, render.stderr)
            self.assertEqual(read_text(md_path), md)

            # --recheck reruns a timed-out no_cycles cell with -no_cycles and recovers
            # a timed-out cyclic default with a no_cycles row.
            recheck_dir = os.path.join(out, "recheck")
            os.makedirs(recheck_dir)
            hdr, fnames, orig_rows = evaluate.read_csv_with_header(csv_path)
            mutated = []
            for r in orig_rows:
                r = dict(r)
                if r["program"] == "fixed_orbit" and r["strategy"] == "no_cycles":
                    r["outcome"] = "timeout"
                    mutated.append(r)
                elif r["program"] == "folded_cyclic_value":
                    if r["strategy"] == "none":
                        r["outcome"] = "timeout"
                        r["baseline"] = "timeout"
                        r["detail"] = "reached: unknown"
                        mutated.append(r)
                else:
                    mutated.append(r)
            recheck_csv = os.path.join(recheck_dir, "ablation.csv")
            with open(recheck_csv, "w", newline="") as f:
                for line in hdr:
                    f.write("# " + line + "\n")
                w = csv.DictWriter(f, fieldnames=fnames, extrasaction="ignore")
                w.writeheader()
                w.writerows(mutated)
            shutil.copy(md_path, os.path.join(recheck_dir, "ablation.md"))
            recheck = run_evaluate(["--no-build", "--recheck", "--out", recheck_dir])
            self.assertEqual(recheck.returncode, 0, recheck.stderr)
            _, _, rec_rows = evaluate.read_csv_with_header(recheck_csv)
            rec_by_key = {(r["program"], r["strategy"]): r for r in rec_rows}
            self.assertEqual(rec_by_key[("fixed_orbit", "no_cycles")]["first_outcome"], "timeout")
            self.assertEqual(rec_by_key[("fixed_orbit", "no_cycles")]["outcome"], "rejects")
            self.assertEqual(
                rec_by_key[("folded_cyclic_value", "no_cycles")]["first_outcome"], "not run"
            )
            self.assertEqual(
                rec_by_key[("folded_cyclic_value", "no_cycles")]["outcome"], "rejects"
            )

    def test_ablation_full_runs_no_cycles_on_acyclic_program(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-full-no-cycles-", dir=temp_parent()
        ) as out:
            proc = run_evaluate([
                "--no-build", "--ablation-full", "--jobs", "2", "--out", out,
                "liquid_bcopy",
            ])
            self.assertEqual(proc.returncode, 0, proc.stderr)
            csv_path = os.path.join(out, "ablation.csv")
            hdr, fnames, rows = evaluate.read_csv_with_header(csv_path)
            meta = evaluate.parse_header_meta(hdr)
            self.assertEqual(meta["ablation_mode"], "full")
            by_key = {(r["program"], r["strategy"]): r for r in rows}
            self.assertEqual(by_key[("liquid_bcopy", "no_cycles")]["outcome"], "same")
            self.assertEqual(by_key[("liquid_bcopy", "all")]["outcome"], "same")

            # Recovering a timed-out baseline from --ablation-full must restore
            # all strategy rows and the no_cycles row for an untagged program.
            rec_dir = os.path.join(out, "recover_full")
            os.makedirs(rec_dir)
            base_row = dict(by_key[("liquid_bcopy", "none")])
            base_row["outcome"] = "timeout"
            base_row["baseline"] = "timeout"
            base_row["detail"] = "reached: unknown"
            rec_csv = os.path.join(rec_dir, "ablation.csv")
            with open(rec_csv, "w", newline="") as f:
                for line in hdr:
                    f.write("# " + line + "\n")
                w = csv.DictWriter(f, fieldnames=fnames, extrasaction="ignore")
                w.writeheader()
                w.writerow(base_row)
            shutil.copy(os.path.join(out, "ablation.md"), os.path.join(rec_dir, "ablation.md"))
            recheck = run_evaluate(["--no-build", "--recheck", "--out", rec_dir])
            self.assertEqual(recheck.returncode, 0, recheck.stderr)
            _, _, rec_rows = evaluate.read_csv_with_header(rec_csv)
            rec_by_key = {(r["program"], r["strategy"]): r for r in rec_rows}
            self.assertEqual(rec_by_key[("liquid_bcopy", "no_cycles")]["first_outcome"], "not run")
            self.assertEqual(rec_by_key[("liquid_bcopy", "no_cycles")]["outcome"], "same")
            self.assertEqual(len(rec_rows), len(rows))


UNIVERSAL_FLOOR_ROWS = {
    "liquid_fft_simpler",
    "liquid_fft",
    "liquid_fft_tests",
    "liquid_fft_full",
    "liquid_fft_full_asserted",
}


class FloorDivisionControlsTest(unittest.TestCase):
    def test_exact_controls_stay_outside_manifest_and_pair_with_dsolve_floor_rows(self):
        rows = evaluate.load_programs()
        by_name = {r[0]: r for r in rows}
        exact_paths = sorted(glob.glob(os.path.join(evaluate.EXAMPLES, "*_exact.gadt")))
        exact_names = {os.path.basename(p)[:-len(".gadt")] for p in exact_paths}
        expected_exact = {
            "liquid_bsearch_simpler_exact",
            "liquid_bsearch_exact",
            "liquid_bsearch_harder_exact",
            "liquid_bsearch2_simpler_exact",
            "liquid_bsearch2_exact",
            "liquid_bsearch2_harder1_exact",
            "liquid_bsearch2_harder2_exact",
            "liquid_bsearch2_harder3_exact",
            "liquid_bsearch2_harder4_exact",
            "liquid_heapsort_exact",
            "liquid_fft_simpler_exact",
            "liquid_fft_exact",
            "liquid_fft_tests_exact",
            "liquid_fft_full_exact",
            "liquid_fft_full_asserted_exact",
        }
        self.assertEqual(
            exact_names,
            expected_exact,
            f"exact controls mismatch: missing={sorted(expected_exact - exact_names)} "
            f"unexpected={sorted(exact_names - expected_exact)}",
        )
        for exact_name in sorted(exact_names):
            self.assertNotIn(
                exact_name,
                by_name,
                f"exact control {exact_name} must stay outside bench/programs.tsv",
            )
            base = exact_name[:-len("_exact")]
            self.assertIn(base, by_name, f"exact control {exact_name} has no manifest twin {base}")
            self.assertEqual(by_name[base][1], "dsolve", base)
            exact_src = read_text(os.path.join(evaluate.EXAMPLES, exact_name + ".gadt"))
            floor_src = read_text(os.path.join(evaluate.EXAMPLES, base + ".gadt"))
            exact_prims = [
                (m.group(1), int(m.group(2)))
                for m in floor_division.EXACT.finditer(exact_src)
            ]
            self.assertTrue(
                exact_prims,
                f"{exact_name}.gadt must declare exact div2/div4",
            )
            self.assertFalse(
                floor_division.EXACT.search(floor_src),
                f"{base}.gadt must not declare exact div2/div4",
            )
            # The fft rows state the floor contract universally (#247) and
            # keep the existential version as a second control.
            existential_path = os.path.join(
                evaluate.EXAMPLES, base + "_existential_floor.gadt")
            universal = base in UNIVERSAL_FLOOR_ROWS
            self.assertEqual(
                os.path.exists(existential_path), universal,
                f"{base}: an existential floor control goes with a universal row",
            )
            sources = {"universal" if universal else "existential": floor_src}
            if universal:
                self.assertNotIn(base + "_existential_floor", by_name)
                sources["existential"] = read_text(existential_path)
            for form, src in sorted(sources.items()):
                lines = src.splitlines()
                for prim, divisor in exact_prims:
                    expected_prefix = (
                        floor_division.FORMS[form](prim, divisor) + " = "
                    )
                    self.assertTrue(
                        any(line.startswith(expected_prefix) for line in lines),
                        f"the {form} version of {base} must declare {expected_prefix!r}",
                    )
            self.assertEqual(
                floor_division.baseline_source_path(base),
                os.path.join(evaluate.EXAMPLES, exact_name + ".gadt"),
            )
        self.assertEqual(
            floor_division.baseline_source_path("liquid_bcopy"),
            os.path.join(evaluate.EXAMPLES, "liquid_bcopy.gadt"),
        )

    def test_universal_bsearch_harder_fixture_matches_variant(self):
        exact_src = read_text(
            os.path.join(evaluate.EXAMPLES, "liquid_bsearch_harder_exact.gadt")
        )
        fixture_path = os.path.join(
            floor_division.FLOOR, "liquid_bsearch_harder.universal.gadt"
        )
        self.assertEqual(
            read_text(fixture_path),
            floor_division.variant(exact_src, "universal"),
        )
        self.assertNotIn(
            "liquid_bsearch_harder.universal.gadt",
            [
                filename
                for _label, filename, _src in floor_division.edits(
                    "liquid_bsearch_harder", "universal"
                )
            ],
            "generated universal fixture must not match hand-edited NAME.FORM.*.gadt",
        )

    def test_baseline_source_path_tracks_evaluate_examples(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-floor-examples-", dir=temp_parent()
        ) as custom_examples, tempfile.TemporaryDirectory(
            prefix="invargent-floor-explicit-", dir=temp_parent()
        ) as explicit_examples:
            exact_file = os.path.join(custom_examples, "only_custom_exact.gadt")
            with open(exact_file, "w", encoding="utf-8") as f:
                f.write("let x = 1\n")
            plain_file = os.path.join(custom_examples, "liquid_bsearch.gadt")
            with open(plain_file, "w", encoding="utf-8") as f:
                f.write("let y = 2\n")
            explicit_exact = os.path.join(explicit_examples, "liquid_bsearch_exact.gadt")
            with open(explicit_exact, "w", encoding="utf-8") as f:
                f.write("let z = 3\n")

            # Patch evaluate.EXAMPLES alone (without patching baseline_source_path).
            with mock.patch.object(evaluate, "EXAMPLES", custom_examples):
                self.assertEqual(
                    floor_division.baseline_source_path("only_custom"),
                    exact_file,
                )
                # Live examples/ has liquid_bsearch_exact.gadt, whereas the patched
                # directory has only liquid_bsearch.gadt.
                self.assertEqual(
                    floor_division.baseline_source_path("liquid_bsearch"),
                    plain_file,
                )
                self.assertEqual(
                    floor_division.baseline_source_path(
                        "liquid_bsearch", examples_dir=explicit_examples
                    ),
                    explicit_exact,
                )

    def test_no_non_control_fixture_declares_exact_division(self):
        # Broader than floor_division.EXACT, which stays anchored to column-one
        # single-line declarations for the rewriter; this guard also catches
        # exact div2/div4 declarations split across lines or using ASCII arrows.
        exact_decl = re.compile(
            r"\bexternal\s+let\s+div([24])\s*:\s*(?:∀|\\forall|forall)\s*"
            r"([A-Za-z_][A-Za-z0-9_']*)\s*\.\s*Integer\s*\(\s*\1\s+\2\s*\)\s*"
            r"(?:→|->)\s*Integer\s+\2\b"
        )
        # Positive and negative checks on multiline and commented layouts.
        multiline_exact = (
            "external let div2 : ∀n. Integer (2 n) → Integer n =\n"
            '  "fun x -> x / 2"\n'
        )
        self.assertIsNotNone(
            exact_decl.search(evaluate.without_comments_and_strings(multiline_exact))
        )
        commented_exact = (
            '(* external let div2 : ∀n. Integer (2 n) → Integer n = "fun x -> x / 2" *)\n'
        )
        self.assertIsNone(
            exact_decl.search(evaluate.without_comments_and_strings(commented_exact))
        )
        offenders = []
        for path in sorted(glob.glob(os.path.join(evaluate.EXAMPLES, "*.gadt"))):
            name = os.path.basename(path)[:-len(".gadt")]
            if name.endswith("_exact"):
                continue
            code = evaluate.without_comments_and_strings(read_text(path))
            if exact_decl.search(code):
                offenders.append(name)
        self.assertEqual(
            offenders,
            [],
            "non-control fixtures must not declare exact div2/div4: "
            + ", ".join(offenders),
        )

    def test_check_program_flags_enforces_exact_control_pairing_and_flags(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-check-flags-", dir=temp_parent()
        ) as scratch:
            ml = os.path.join(scratch, "suite.ml")
            tsv = os.path.join(scratch, "programs.tsv")

            def run_check(ml_src, tsv_src):
                with open(ml, "w", encoding="utf-8") as f:
                    f.write(ml_src)
                with open(tsv, "w", encoding="utf-8") as f:
                    f.write(tsv_src)
                return subprocess.run(
                    [CHECK_FLAGS_EXE, ml, tsv],
                    cwd=ROOT,
                    capture_output=True,
                    text=True,
                    timeout=30,
                )

            ok_ml = (
                'let fixtures = [\n'
                '  fixture ~test_annot:true "prog";\n'
                '  fixture ~test_annot:true "prog_exact";\n'
                ']\n'
            )
            ok_tsv = "prog\tdsolve\t-full_annot\t\t\n"
            res = run_check(ok_ml, ok_tsv)
            self.assertEqual(res.returncode, 0, res.stderr)

            unpaired_ml = (
                'let fixtures = [\n'
                '  fixture "prog";\n'
                '  fixture "orphan_exact";\n'
                ']\n'
            )
            res_unpaired = run_check(unpaired_ml, "prog\tdsolve\t\t\t\n")
            self.assertNotEqual(res_unpaired.returncode, 0)
            self.assertIn("exact control has no matching row orphan", res_unpaired.stderr)

            mismatch_ml = (
                'let fixtures = [\n'
                '  fixture ~test_annot:true "prog";\n'
                '  fixture "prog_exact";\n'
                ']\n'
            )
            # An -auto row takes its search flags from the settings table.
            auto_tsv = "prog\tdsolve\t-full_annot -auto\t\t\n"
            auto_ml = ok_ml.replace("true", "true ~prefer_guess:true")
            settings = Path(scratch, "auto_settings.tsv")
            for table, message in (
                ("# comment\n\nprog\t4\t-prefer_guess\n", None),
                ("prog\t4\t-prefer_bound_to_local\n", 'prog: expected "-full_annot -prefer_guess"'),
                ("", "prog: -auto without an entry"),
                (None, "prog: -auto without an entry"),
                ("prog\t4\t-prefer_guess\nq\t2\t-prefer_guess\n", "q: auto_settings.tsv has an entry"),
                ("prog\t4\t-prefer_guess\nprog\t4\t-prefer_guess\n", "duplicate settings for prog"),
                ("prog\t1\t-prefer_guess\n", "line 1: expected program, attempt"),
                ("prog\t04\t-prefer_guess\n", "line 1: expected program, attempt"),
                ("prog\t4\t\n", "line 1: expected program, attempt"),
                ("prog\t4\n", "line 1: expected program, attempt"),
            ):
                settings.unlink(missing_ok=True)
                if table is not None:
                    settings.write_text(table, encoding="utf-8")
                with self.subTest(table=table):
                    res_auto = run_check(auto_ml, auto_tsv)
                    if message is None:
                        self.assertEqual(res_auto.returncode, 0, res_auto.stderr)
                    else:
                        self.assertEqual(res_auto.returncode, 1, res_auto.stderr)
                        self.assertIn(message, res_auto.stderr)
            settings.unlink()

            res_mismatch = run_check(mismatch_ml, ok_tsv)
            self.assertNotEqual(res_mismatch.returncode, 0)
            self.assertIn(
                'exact control flags "" disagree with "-full_annot" in row prog',
                res_mismatch.stderr,
            )

            listed_exact_tsv = ok_tsv + "prog_exact\tdsolve\t-full_annot\t\t\n"
            res_listed = run_check(ok_ml, listed_exact_tsv)
            self.assertNotEqual(res_listed.returncode, 0)
            self.assertIn(
                "prog_exact: exact control must stay outside the manifest",
                res_listed.stderr,
            )

            # An existential floor control follows the same three rules.
            floor_ml = (
                'let fixtures = [\n'
                '  fixture ~test_annot:true "prog";\n'
                '  fixture ~test_annot:true "prog_existential_floor";\n'
                ']\n'
            )
            self.assertEqual(run_check(floor_ml, ok_tsv).returncode, 0)
            res_floor_unpaired = run_check(
                'let fixtures = [\n'
                '  fixture "prog";\n'
                '  fixture "orphan_existential_floor";\n'
                ']\n',
                "prog\tdsolve\t\t\t\n",
            )
            self.assertNotEqual(res_floor_unpaired.returncode, 0)
            self.assertIn(
                "existential-floor control has no matching row orphan",
                res_floor_unpaired.stderr,
            )
            res_floor_mismatch = run_check(
                'let fixtures = [\n'
                '  fixture ~test_annot:true "prog";\n'
                '  fixture "prog_existential_floor";\n'
                ']\n',
                ok_tsv,
            )
            self.assertNotEqual(res_floor_mismatch.returncode, 0)
            self.assertIn(
                'existential-floor control flags "" disagree with "-full_annot" in row prog',
                res_floor_mismatch.stderr,
            )
            res_floor_listed = run_check(
                floor_ml,
                ok_tsv + "prog_existential_floor\tdsolve\t-full_annot\t\t\n",
            )
            self.assertNotEqual(res_floor_listed.returncode, 0)
            self.assertIn(
                "prog_existential_floor: existential-floor control must stay "
                "outside the manifest",
                res_floor_listed.stderr,
            )

    def test_floor_division_tables_escape_cells(self):
        # floor_division.row must escape backslashes before pipes across
        # all three tables (Whole programs, Edited variants, and other
        # division-primitive programs).
        cell = r"a \ b | c \| d"
        escaped = r"a \\ b \| c \\\| d"
        self.assertEqual(floor_division.row([cell]), f"| {escaped} |")

        sig_orig = [r"val f : a \ b | c \| d"]
        sig_other = [r"val g : x \ y | z \| w"]
        edit_label = r"guard a \ b | c \| d"
        results = {
            r"whole_div\1|2\|3": {
                "primitives": ["div2"],
                "calls": 1,
                "original": {
                    "outcome": "accepts",
                    "signature": sig_orig,
                    "time": "0.10",
                    "annotations": 0,
                },
                "existential": {
                    "outcome": "rejects",
                    "time": "0.20",
                    "annotations": 0,
                    "message": r"a \ b | c \| d",
                },
                "universal": {
                    "outcome": "accepts",
                    "signature": sig_other,
                    "time": "0.30",
                    "annotations": 0,
                },
                "edits": {
                    "existential": [
                        {
                            "file": r"whole_div.existential.a\b|c\|d.gadt",
                            "edit": edit_label,
                            "outcome": "accepts",
                            "signature": sig_orig,
                            "time": "0.25",
                            "annotations": 0,
                        }
                    ],
                    "universal": [],
                },
            },
            r"whole_plain\1|2\|3": {
                "primitives": [],
                "calls": 0,
                "original": {
                    "outcome": "checker error",
                    "time": "0.05",
                    "annotations": 0,
                },
                "edits": {"existential": [], "universal": []},
            },
            r"other_div\1|2\|3": {
                "primitives": ["div2"],
                "calls": 1,
                "original": {
                    "outcome": "accepts",
                    "signature": sig_orig,
                    "time": "0.11",
                    "annotations": 0,
                },
                "existential": {
                    "outcome": "checker rejects",
                    "time": "0.21",
                    "annotations": 0,
                },
                "universal": {
                    "outcome": "accepts",
                    "signature": sig_other,
                    "time": "0.31",
                    "annotations": 0,
                },
                "edits": {"existential": [], "universal": []},
            },
        }
        args = types.SimpleNamespace(infer_timeout=180)
        md = floor_division.markdown(
            results,
            [r"whole_div\1|2\|3", r"whole_plain\1|2\|3"],
            ["test: 1"],
            args,
        )
        # Whole programs table: primitive row and non-primitive row.
        # Plain-text cells double backslashes before escaping pipes; inline
        # code spans from sig_cell escape only pipes so GFM keeps literal
        # backslashes undoubled.
        self.assertIn(
            r"| whole_div\\1\|2\\\|3 | accepts "
            r"| `val f : a \ b \| c \\| d` | 0.10 "
            r"| rejects |  | 0.20 "
            r"| guard a \\ b \| c \\\| d "
            r"| accepts, other types | `val g : x \ y \| z \\| w` | 0.30 "
            r"| no matching signature |",
            md,
        )
        self.assertIn(
            r"| whole_plain\\1\|2\\\|3 | checker error "
            r"|  | 0.05 | no division primitive |  |  | baseline unavailable "
            r"| no division primitive |  |  | baseline unavailable |",
            md,
        )
        # Edited variants table.
        self.assertIn(
            r"| whole_div.existential.a\\b\|c\\\|d.gadt "
            r"| guard a \\ b \| c \\\| d | accepts | same | 0.25 |",
            md,
        )
        # Other division-primitive programs table.
        self.assertIn(
            r"| other_div\\1\|2\\\|3 | accepts "
            r"| `val f : a \ b \| c \\| d` | 0.11 "
            r"| checker rejects |  | 0.21 "
            r"| accepts, other types | `val g : x \ y \| z \\| w` | 0.31 |",
            md,
        )


class SelectionValidationTest(unittest.TestCase):
    def test_select_programs_and_parse_solvers_helpers(self):
        rows = [
            ["p_dsolve", "dsolve", "", "", ""],
            ["p_sprint", "sprint", "", "", ""],
        ]
        self.assertEqual(
            evaluate.select_programs(rows, programs=["p_sprint", "p_sprint"]),
            [rows[1]],
        )
        self.assertEqual(
            evaluate.select_programs(rows, tiers=["dsolve"]),
            [rows[0]],
        )
        with self.assertRaisesRegex(
            ValueError, r"selection matches no programs: tier\(s\) 'bogus'"
        ):
            evaluate.select_programs(rows, tiers=["bogus"])
        with self.assertRaisesRegex(ValueError, r"unknown program\(s\): 'missing'"):
            evaluate.select_programs(rows, programs=["p_dsolve", "missing"])
        with self.assertRaisesRegex(
            ValueError,
            r"selection matches no programs: program\(s\) 'p_sprint' and tier\(s\) 'dsolve'",
        ):
            evaluate.select_programs(rows, programs=["p_sprint"], tiers=["dsolve"])
        with self.assertRaisesRegex(
            ValueError, r"selection matches no programs: tier\(s\) 'gadt'"
        ):
            evaluate.select_programs(rows, tiers=["gadt"])
        with self.assertRaisesRegex(
            ValueError, r"selection matches no programs: manifest"
        ):
            evaluate.select_programs([])

        self.assertEqual(evaluate.parse_solvers(""), [])
        self.assertEqual(
            evaluate.parse_solvers("spacer,golem,spacer"), ["spacer", "golem"]
        )
        with self.assertRaisesRegex(ValueError, r"unknown solver\(s\): 'spcer'"):
            evaluate.parse_solvers("spacer,spcer")

    def test_cli_rejects_empty_or_unknown_selections_before_writing(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-bad-select-", dir=temp_parent()
        ) as scratch:
            cases = [
                ("unknown_program", ["no_such_program"], ["unknown program(s)", "no_such_program"], None),
                ("mixed_program", ["broader_guard", "no_such_program"], ["unknown program(s)", "no_such_program"], None),
                ("ablation_unknown_program", ["--ablation", "no_such_program"], ["unknown program(s)", "no_such_program"], None),
                ("reached_only_unknown_program", ["--reached-only", "no_such_program"], ["unknown program(s)", "no_such_program"], None),
                ("export_only_unknown_program", ["--export-only", "no_such_program"], ["unknown program(s)", "no_such_program"], None),
                ("unknown_tier", ["--tier", "no_such_tier"], ["invalid choice", "no_such_tier"], None),
                ("mixed_tier", ["--tier", "dsolve", "--tier", "no_such_tier"], ["invalid choice", "no_such_tier"], None),
                (
                    "empty_intersection",
                    ["--tier", "dsolve", "broader_guard"],
                    ["selection matches no programs", "broader_guard", "dsolve"],
                    None,
                ),
                (
                    "ablation_empty_intersection",
                    ["--ablation", "--tier", "dsolve", "broader_guard"],
                    ["selection matches no programs", "broader_guard", "dsolve"],
                    None,
                ),
                (
                    "reached_only_empty_intersection",
                    ["--reached-only", "--tier", "dsolve", "broader_guard"],
                    ["selection matches no programs", "broader_guard", "dsolve"],
                    None,
                ),
                ("unknown_solver", ["--solvers", "spcer", "broader_guard"], ["unknown solver(s)", "spcer"], None),
                ("mixed_solver", ["--solvers", "spacer,spcer", "broader_guard"], ["unknown solver(s)", "spcer"], None),
                ("trailing_comma_solver", ["--solvers", "spacer,", "broader_guard"], ["unknown solver(s)", "''"], None),
                ("padded_solver", ["--solvers", " spacer", "broader_guard"], ["unknown solver(s)", "' spacer'"], None),
                ("ablation_unknown_solver", ["--ablation", "--solvers", "spcer", "broader_guard"], ["unknown solver(s)", "spcer"], None),
                ("reached_only_unknown_solver", ["--reached-only", "--solvers", "spcer", "broader_guard"], ["unknown solver(s)", "spcer"], None),
                ("export_only_unknown_solver", ["--export-only", "--solvers", "spcer", "broader_guard"], ["unknown solver(s)", "spcer"], None),
                (
                    "uninstalled_solver_default",
                    ["--solvers", "eldarica", "broader_guard"],
                    ["no requested CHC solver is installed", "eldarica"],
                    dict(os.environ, PATH=scratch),
                ),
            ]
            for label, extra_args, expected_fragments, env in cases:
                with self.subTest(label=label):
                    out = os.path.join(scratch, label)
                    proc = run_evaluate(["--out", out] + extra_args, env=env)
                    self.assertNotEqual(proc.returncode, 0, label)
                    for fragment in expected_fragments:
                        self.assertIn(fragment, proc.stderr, label)
                    self.assertFalse(
                        os.path.exists(out),
                        f"{label} created output directory {out}",
                    )

            # Existing CSV in --out stays untouched on a rejected selection.
            existing_out = os.path.join(scratch, "existing_out")
            os.makedirs(existing_out)
            existing_csv = os.path.join(existing_out, "results.csv")
            with open(existing_csv, "w", encoding="utf-8") as f:
                f.write("sentinel\n")
            proc = run_evaluate(["--out", existing_out, "no_such_program"])
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("no_such_program", proc.stderr)
            self.assertEqual(read_text(existing_csv), "sentinel\n")

    def test_recheck_and_render_modes_reject_program_and_tier_selections(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-render-select-", dir=temp_parent()
        ) as scratch:
            # Populate a valid existing CSV/MD pair for render modes so a
            # missing refusal would succeed and overwrite the report instead of
            # failing on a missing file.
            populated = os.path.join(scratch, "populated")
            os.makedirs(populated)
            ablation_csv = os.path.join(populated, "ablation.csv")
            ablation_md = os.path.join(populated, "ablation.md")
            entry_csv = os.path.join(populated, "entry_any.csv")
            entry_md = os.path.join(populated, "entry_any.md")
            with open(ablation_csv, "w", encoding="utf-8", newline="") as f:
                f.write("# invargent: deadbeef\n# strategies: combined_guards\n")
                w = csv.writer(f)
                w.writerow(["program", "tier", "strategy", "outcome", "time",
                            "baseline", "baseline_time", "detail"])
                w.writerow(["broader_guard", "sprint", "none", "accepts", "0.01",
                            "accepts", "0.01", "reached: combined_guards"])
                w.writerow(["broader_guard", "sprint", "combined_guards", "rejects",
                            "0.01", "accepts", "0.01", "failed"])
            with open(ablation_md, "w", encoding="utf-8") as f:
                f.write("sentinel ablation\n")
            with open(entry_csv, "w", encoding="utf-8", newline="") as f:
                f.write("# invargent: deadbeef\n")
                w = csv.writer(f)
                w.writerow(["program", "tier", "entries_differ", "answer_solves",
                            "any_answer_solves", "any_answer_stops_at",
                            "spacer", "spacer_model", "any_spacer"])
                w.writerow(["broader_guard", "sprint", "no", "passes",
                            "passes", "", "sat", "passes", "sat"])
            with open(entry_md, "w", encoding="utf-8") as f:
                f.write("sentinel entry\n")

            cases = [
                ("recheck_program", ["--recheck", "broader_guard"], "--recheck"),
                ("recheck_tier", ["--recheck", "--tier", "dsolve"], "--recheck"),
                ("recheck_both", ["--recheck", "--tier", "sprint", "broader_guard"], "--recheck"),
                ("ablation_render_program", ["--ablation-render", "broader_guard"], "--ablation-render"),
                ("ablation_render_tier", ["--ablation-render", "--tier", "dsolve"], "--ablation-render"),
                ("ablation_render_both", ["--ablation-render", "--tier", "sprint", "broader_guard"], "--ablation-render"),
                ("entry_any_render_program", ["--entry-any-render", "broader_guard"], "--entry-any-render"),
                ("entry_any_render_tier", ["--entry-any-render", "--tier", "dsolve"], "--entry-any-render"),
                ("entry_any_render_both", ["--entry-any-render", "--tier", "sprint", "broader_guard"], "--entry-any-render"),
            ]
            for label, extra_args, mode_flag in cases:
                with self.subTest(label=label):
                    fresh_out = os.path.join(scratch, label)
                    proc = run_evaluate(["--out", fresh_out] + extra_args)
                    self.assertNotEqual(proc.returncode, 0, label)
                    self.assertIn(mode_flag, proc.stderr, label)
                    self.assertIn(
                        "cannot be combined with program or --tier selection",
                        proc.stderr,
                        label,
                    )
                    self.assertFalse(os.path.exists(fresh_out), label)

                    proc_pop = run_evaluate(["--out", populated] + extra_args)
                    self.assertNotEqual(proc_pop.returncode, 0, label)
                    self.assertIn(mode_flag, proc_pop.stderr, label)
                    self.assertIn(
                        "cannot be combined with program or --tier selection",
                        proc_pop.stderr,
                        label,
                    )
            self.assertEqual(read_text(ablation_md), "sentinel ablation\n")
            self.assertEqual(read_text(entry_md), "sentinel entry\n")

    def test_floor_division_rejects_invalid_or_empty_selections_before_building(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-floor-select-", dir=temp_parent()
        ) as scratch:
            # Put trap executables ahead of PATH so any build attempt fails loud.
            fake_bin = os.path.join(scratch, "bin")
            os.makedirs(fake_bin)
            dune_trap = os.path.join(scratch, "dune-called")
            dune = os.path.join(fake_bin, "dune")
            with open(dune, "w", encoding="utf-8") as f:
                f.write(f"#!{sys.executable}\nopen({dune_trap!r}, 'w').close()\n")
            os.chmod(dune, 0o755)
            z3 = os.path.join(fake_bin, "z3")
            with open(z3, "w", encoding="utf-8") as f:
                f.write(f"#!{sys.executable}\nprint('Z3 version 5.4.1 - 64 bit')\n")
            os.chmod(z3, 0o755)
            env = dict(os.environ, PATH=fake_bin)

            cases = [
                ("unknown_program", ["no_such_program"], ["unknown program(s)", "no_such_program"]),
                ("mixed_unknown", ["liquid_bcopy", "no_such_program"], ["unknown program(s)", "no_such_program"]),
                ("non_dsolve_program", ["broader_guard"], ["selection matches no programs", "broader_guard", "dsolve"]),
                (
                    "mixed_non_dsolve",
                    ["liquid_bcopy", "broader_guard"],
                    ["cannot run selected program(s)", "'broader_guard'", "not 'dsolve'"],
                ),
                (
                    "dsolve_without_division_or_whole",
                    ["liquid_bcopy_simpler"],
                    ["cannot run selected program(s)", "'liquid_bcopy_simpler'", "exact div2/div4"],
                ),
                (
                    "mixed_dsolve_without_division_or_whole",
                    ["liquid_bcopy", "liquid_bcopy_simpler"],
                    ["cannot run selected program(s)", "'liquid_bcopy_simpler'", "exact div2/div4"],
                ),
            ]
            for label, prog_args, expected_fragments in cases:
                with self.subTest(label=label):
                    out = os.path.join(scratch, label)
                    proc = run_floor(["--out", out] + prog_args, env=env)
                    self.assertNotEqual(proc.returncode, 0, label)
                    for fragment in expected_fragments:
                        self.assertIn(fragment, proc.stderr, label)
                    self.assertFalse(os.path.exists(out), label)
                    self.assertFalse(os.path.exists(dune_trap), label)

            existing_out = os.path.join(scratch, "existing_out")
            os.makedirs(existing_out)
            existing_csv = os.path.join(existing_out, "floor_division.csv")
            with open(existing_csv, "w", encoding="utf-8") as f:
                f.write("sentinel\n")
            proc = run_floor(["--out", existing_out, "broader_guard"], env=env)
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("selection matches no programs", proc.stderr)
            self.assertEqual(read_text(existing_csv), "sentinel\n")
            self.assertFalse(os.path.exists(dune_trap))


class AutoRowTest(unittest.TestCase):
    ROW = ["non_pointwise_leq", "gadt", "-full_annot -auto", "", "a note"]
    WINNER = "InvarGenT: Auto settings: -prefer_guess (attempt 3)\n"
    ATTEMPTS = ("InvarGenT: Auto attempt 1 (initial): timeout (1.250s)\n"
                "InvarGenT: Auto attempt 2 (-prefer_bound_to_local): failed (0.500s)\n"
                "InvarGenT: Auto attempt 3 (-prefer_guess): ok (0.125s)\n")

    def test_one_search_replaces_auto_alone(self):
        plain = ["p", "sprint", "-full_annot", "cyclic", ""]
        self.assertEqual(evaluate.one_search([plain, self.ROW]), [
            plain, ["non_pointwise_leq", "gadt", "-full_annot -prefer_guess", "", "a note"]])
        with self.assertRaisesRegex(ValueError, "p: no entry in bench/auto_settings.tsv"):
            evaluate.one_search([["p", "sprint", "-auto", "", ""]])
        # An artifact of a run without -auto rows has no table.
        with mock.patch.object(evaluate, "load_auto_settings", side_effect=FileNotFoundError):
            self.assertEqual(evaluate.one_search([plain]), [plain])
        rows = evaluate.load_programs()
        auto = {row[0] for row in rows if "-auto" in row[2].split()}
        self.assertEqual(auto, set(evaluate.load_auto_settings()))
        self.assertEqual(
            {old[0] for old, new in zip(rows, evaluate.one_search(rows)) if old != new}, auto)

    def evaluate(self, first, *, entry="inferred"):
        """Evaluate ROW on a compiler whose first run prints `first`."""
        commands = []

        def fake_run_split(cmd, timeout, cwd=None, stdin=None):
            if cmd[0] == evaluate.EXE:
                commands.append(cmd)
                if "-horn" in cmd:
                    Path(cwd, cmd[cmd.index("-horn") + 1]).write_text(
                        SYNTHETIC_HORN_EXPORT, encoding="utf-8")
                if "-no_sig" not in cmd:
                    Path(cwd, "non_pointwise_leq.gadti").write_text(
                        SYNTHETIC_GADTI, encoding="utf-8")
                    return 0, first, "", 2.0
                return 0, "", "", 0.01
            return 0, "sat\n(define-fun pre_f ((n Int)) Bool true)\n", "", 0.01

        args = types.SimpleNamespace(infer_timeout=180, answer_timeout=None, chc_timeout=60,
                                     check_timeout=60000, entry=entry, export_only=False,
                                     compiler=None, keep=False)
        with mock.patch.object(evaluate, "run_split", side_effect=fake_run_split):
            return evaluate.evaluate(self.ROW, args, ["spacer", "spacer_int"]), commands

    def test_main_table_records_the_winner_and_reuses_it(self):
        checker = "Checker: 7 obligations, 1 solver queries (0 quantified), 0.004s\n"
        res, commands = self.evaluate(self.ATTEMPTS + self.WINNER + checker)
        self.assertNotIn("tool_error", res)
        self.assertEqual([res[c] for c in ("flags", *evaluate.AUTO_COLUMNS, "infer_time")],
                         ["-full_annot -auto", "3", "-prefer_guess", "1.750", "2.00"])
        self.assertIn("-auto", commands[0])
        self.assertGreater(len(commands), 3)
        for cmd in commands[1:]:
            self.assertNotIn("-auto", cmd)
            self.assertIn("-prefer_guess", cmd)
            self.assertIn("-full_annot", cmd)
        # Without -time the compiler prints no attempt lines.
        res, commands = self.evaluate(self.WINNER, entry="any")
        self.assertEqual((res["auto_attempt"], res.get("auto_failed_time")), ("3", None))
        self.assertNotIn("-auto", sum(commands[1:], []))
        for out, message in ((self.ATTEMPTS + checker, "one line of -auto settings, found 0"),
                             (2 * self.WINNER + checker, "one line of -auto settings, found 2"),
                             (self.WINNER.replace("3", "0") + checker, "found 0"),
                             (self.WINNER + checker, "each of the 3 -auto attempts, found 0")):
            with self.subTest(message=message):
                self.assertIn(message, self.evaluate(out)[0]["tool_error"])

    def test_every_ablation_mode_runs_the_winning_settings(self):
        with tempfile.TemporaryDirectory(dir=temp_parent()) as scratch:
            def table(name, *options):
                proc = run_evaluate(["--no-build", *options, "--out", scratch,
                                     *([] if options == ("--recheck",) else ["capped_pair"])])
                self.assertEqual(proc.returncode, 0, proc.stderr)
                _, _, rows = evaluate.read_csv_with_header(Path(scratch, name))
                self.assertTrue(rows)
                self.assertEqual({r["flags"] for r in rows}, {"-iterations_timeout 24"})
                return rows
            # Without the settings, this program is rejected.
            for row in (*table("ablation_single_pass.csv", "--ablation-single-pass"),
                        *table("ablation.csv", "--ablation-full"),
                        *table("ablation.csv", "--recheck")):
                self.assertEqual(row["baseline"], "accepts")
            self.assertEqual(table("reached.csv", "--reached-only")[0]["verdict"], "accepts")

    def test_a_changed_winner_is_refused(self):
        with tempfile.TemporaryDirectory(dir=temp_parent()) as scratch:
            path = Path(scratch, "results.csv")
            header = "program,flags,auto_attempt,auto_settings\nbroader_guard,,,\n"
            path.write_text(header + "capped_pair,-auto,5,-iterations_timeout 24\n")
            evaluate.check_auto_winners(path)
            for row in ("capped_pair,-auto,5,-prefer_guess", "capped_pair,-auto,4,-iterations_timeout 24",
                        "capped_pair,-auto,,", "broader_guard2,-auto,2,-prefer_guess"):
                path.write_text(header + row + "\n")
                with self.subTest(row=row), self.assertRaisesRegex(ValueError, "-auto won with"):
                    evaluate.check_auto_winners(path)

    def test_floor_division_runs_the_winning_settings(self):
        with tempfile.TemporaryDirectory(dir=temp_parent()) as scratch, \
             mock.patch.object(floor_division, "run_one", side_effect=RuntimeError) as run, \
             mock.patch.object(sys, "argv", ["floor_division.py", "--no-build", "--out", scratch,
                                             "liquid_fft_simpler"]), \
             self.assertRaises(RuntimeError):
            floor_division.main()
        self.assertTrue(run.call_args_list)
        for call in run.call_args_list:
            self.assertEqual(call.args[1], ["-same_with_assertions"])


class BuildProfileTest(unittest.TestCase):
    def test_a_compiler_names_its_profile(self):
        self.assertEqual(evaluate.compiler_profile(evaluate.EXE), "release")
        self.assertEqual(evaluate.compiler_profile(evaluate.DEV_EXE), "dev")
        with tempfile.TemporaryDirectory(dir=temp_parent()) as scratch:
            older = Path(scratch, "older")
            self.assertEqual(evaluate.compiler_profile(older), "missing")
            for body in ("echo \"unknown option '-build_profile'.\" >&2; exit 2", "echo two words"):
                older.write_text(f"#!/bin/sh\n{body}\n", encoding="utf-8")
                older.chmod(0o755)
                with self.subTest(body=body):
                    self.assertEqual(evaluate.compiler_profile(older), "unknown")

    def test_a_checkout_that_was_never_built_builds_the_measured_compiler(self):
        with tempfile.TemporaryDirectory(dir=temp_parent()) as scratch:
            root = os.path.realpath(scratch)
            build_dir = os.path.join(root, "_build", evaluate.MEASURED_PROFILE)
            exe = os.path.join(build_dir, "default", "src", "Main.exe")
            Path(root, "src").mkdir()
            # A workspace file keeps dune from taking a parent directory as the root.
            for name, text in (
                    ("dune-workspace", "(lang dune 3.0)\n"),
                    ("dune-project", "(lang dune 3.0)\n"),
                    ("src/dune", "(executable (name Main))\n"
                                 "(rule (with-stdout-to Profile.ml\n"
                                 " (echo \"let name = \\\"%{profile}\\\"\")))\n"),
                    ("src/Main.ml", "let () = print_endline Profile.name\n")):
                Path(root, name).write_text(text, encoding="utf-8")
            with mock.patch.multiple(evaluate, ROOT=root, MEASURED_BUILD_DIR=build_dir, EXE=exe):
                evaluate.prepare_compiler()
                self.assertEqual(evaluate.compiler_profile(evaluate.EXE), "release")
                evaluate.prepare_compiler()  # _build now exists

    def test_a_dev_build_is_refused(self):
        for module, program in ((evaluate, "broader_guard"), (floor_division, "liquid_bcopy")):
            with self.subTest(module=module.__name__), \
                 tempfile.TemporaryDirectory(dir=temp_parent()) as scratch:
                out = Path(scratch, "out")
                argv = [module.__name__, "--no-build", "--out", str(out), program]
                with mock.patch.object(evaluate, "EXE", evaluate.DEV_EXE), \
                     mock.patch.object(sys, "argv", argv), \
                     mock.patch.object(module.shutil, "which", return_value="z3"), \
                     self.assertRaisesRegex(SystemExit, "expected a release build, found profile 'dev'"):
                    module.main()
                self.assertFalse(out.exists())

    def test_every_table_says_whether_its_compiler_was_built(self):
        for module, options, program in (
                (evaluate, [], "broader_guard"), (evaluate, ["--entry", "any"], "broader_guard"),
                (evaluate, ["--export-only"], "broader_guard"),
                (evaluate, ["--round-trip"], "broader_guard"),
                (evaluate, ["--reached-only"], "broader_guard"),
                (evaluate, ["--ablation"], "broader_guard"),
                (evaluate, ["--ablation-single-pass"], "broader_guard"),
                (floor_division, [], "liquid_bcopy")):
            for skip, built in (([], True), (["--no-build"], False)):
                with self.subTest(module=module.__name__, options=options, built=built), \
                     tempfile.TemporaryDirectory(dir=temp_parent()) as out, \
                     mock.patch.object(sys, "argv", [module.__name__, *skip, *options,
                                                     "--out", out, program]), \
                     mock.patch.object(evaluate, "prepare_compiler") as prepare, \
                     mock.patch.object(evaluate, "toolchain", side_effect=KeyboardInterrupt) as lines:
                    with self.assertRaises(KeyboardInterrupt):
                        module.main()
                    prepare.assert_called_once_with(build=built)
                    self.assertEqual(lines.call_args.kwargs["built"], built)

    def test_a_dev_build_between_two_steps_leaves_the_measured_compiler(self):
        measured = evaluate.file_sha256(evaluate.EXE)
        proc = evaluate.dune_build("src/Main.exe", capture_output=True, text=True)
        # A suite that holds the build lock stops this build, and only dune says so.
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertEqual(evaluate.compiler_profile(evaluate.DEV_EXE), "dev")
        self.assertEqual(evaluate.file_sha256(evaluate.EXE), measured)
        evaluate.prepare_compiler(build=False)

    def test_only_a_fresh_build_may_leave_out_its_profile(self):
        with mock.patch.object(evaluate.subprocess, "run"), \
             mock.patch.object(evaluate, "compiler_profile") as profile:
            profile.return_value = "unknown"
            evaluate.prepare_compiler()
            for build, found in ((False, "unknown"), (True, "dev"), (False, "missing")):
                profile.return_value = found
                with self.subTest(build=build, found=found), self.assertRaises(SystemExit):
                    evaluate.prepare_compiler(build=build)

    def test_a_supplied_dev_compiler_is_recorded(self):
        with tempfile.TemporaryDirectory(dir=temp_parent()) as out:
            proc = run_evaluate(["--export-only", "--compiler", evaluate.DEV_EXE,
                                 "--out", out, "broader_guard"])
            self.assertEqual(proc.returncode, 0, proc.stderr)
            header, _, _ = evaluate.read_csv_with_header(Path(out, "export_only.csv"))
            self.assertEqual(evaluate.parse_header_meta(header)["profile"], "dev")

    def test_replays_of_older_revisions_build_and_record_release(self):
        execute = subprocess.run
        builds = []

        def run(cmd, **kwargs):
            if cmd[0] == "dune":
                builds.append(cmd)
            return (subprocess.CompletedProcess(cmd, 0) if cmd[0] in ("dune", "tar")
                    else execute(cmd, **kwargs))

        def git(command, path):
            if path.endswith("results.csv"):
                return b"program,tier,invargent,detail,flags\np,sprint,accepts,,\n"
            if path.endswith("toolchain.txt"):
                return "invargent: {}\nocaml: {}\nspacer: {}\ndate: d\nmachine: m\n".format(
                    pre_witness.REVISION, evaluate.first_line(["ocamlopt", "-version"]),
                    evaluate.first_line(["z3", "--version"])).encode()
            return b""

        with tempfile.TemporaryDirectory(dir=temp_parent()) as scratch, \
             mock.patch.object(subprocess, "run", run), \
             mock.patch.object(pre_witness, "git", lambda *args: git(*args[:2])), \
             mock.patch.object(invariant_replay, "git"):
            old, new = Path(scratch, "old"), Path(scratch, "new")
            new.mkdir()
            with mock.patch.object(Path, "read_bytes", autospec=True, return_value=(
                    b"  | Checker.Rejected {msg; loc; _} ->\n")), \
                 mock.patch.object(Path, "write_bytes", autospec=True), \
                 mock.patch.object(sys, "argv", ["pre_witness.py", "--out", str(old)]), \
                 contextlib.redirect_stdout(io.StringIO()):
                pre_witness.main()
            header, _, _ = evaluate.read_csv_with_header(old / "pre_witness.csv")
            self.assertEqual(evaluate.parse_header_meta(header)["profile"], "release")
            results = new / "results.csv"
            results.write_text(
                "# invargent: abc\n# ocaml: {}\n# z3: {}\n# limits: {}\n"
                "program,invargent\np,rejects\n".format(
                    evaluate.first_line(["ocamlopt", "-version"]),
                    evaluate.first_line(["z3", "--version"]),
                    evaluate.format_checker_limit(60000)), encoding="utf-8")
            with contextlib.redirect_stdout(io.StringIO()) as stdout, \
                 contextlib.redirect_stderr(io.StringIO()):
                invariant_replay.replay_results(new, results, "abc")
        self.assertIn("# profile: release\n", stdout.getvalue())
        self.assertEqual([cmd[:4] for cmd in builds],
                         [["dune", "build", "--profile", "release"]] * 2)


class RedirectedBuildTest(unittest.TestCase):
    """Each script that builds an executable and runs it, on a small real project whose
    default executables are stale and whose plain `dune build` puts its output elsewhere."""

    PROGRAMS = ("Main", "GuardProbe", "ShapeProbe", "FaultProbe", "CheckProgramFlags")
    REDIRECTIONS = ("DUNE_BUILD_DIR", "workspace")

    def executable(self, root, name):
        return root / "_build/default/src" / (name + ".exe")

    def version(self, path):
        return subprocess.run([path], capture_output=True, text=True, check=True).stdout.strip()

    @contextlib.contextmanager
    def redirected(self, how):
        """The root of the project, while `how` redirects a plain `dune build` there."""
        env = {name: value for name, value in os.environ.items()
               if name not in ("DUNE_BUILD_DIR", "DUNE_ROOT")}
        with self.subTest(redirected_by=how), \
             tempfile.TemporaryDirectory(dir=temp_parent()) as outer:
            outer = Path(outer).resolve()
            root = outer / "project"
            (root / "src").mkdir(parents=True)
            (root / "dune-project").write_text("(lang dune 3.0)\n", encoding="utf-8")
            (root / "src/dune").write_text(
                f"(executables (names {' '.join(self.PROGRAMS)}))\n", encoding="utf-8")
            for program in self.PROGRAMS:
                (root / "src" / (program + ".ml")).write_text(
                    "let () = print_endline Version.name\n", encoding="utf-8")
            version = root / "src/Version.ml"
            version.write_text('let name = "stale"\n', encoding="utf-8")
            subprocess.run(["dune", "build", "--root", root, "--build-dir", root / "_build",
                            *(f"src/{program}.exe" for program in self.PROGRAMS)],
                           cwd=root, env=env, check=True, capture_output=True)
            self.assertEqual(self.version(self.executable(root, "Main")), "stale")
            version.write_text('let name = "fresh"\n', encoding="utf-8")
            if how == "workspace":
                (outer / "dune-workspace").write_text("(lang dune 3.0)\n", encoding="utf-8")
            else:
                env[how] = str(outer / "elsewhere")
            with mock.patch.dict(os.environ, env, clear=True), \
                 mock.patch.object(evaluate, "ROOT", str(root)):
                yield root

    def assertRunsFresh(self, script, root, *programs):
        """Whether `script`, called with a hook, has built `programs` when it calls the hook."""
        found = []

        def hook(*_args, **_kwargs):
            found.extend(self.version(self.executable(root, name)) for name in programs)
            raise ValueError("the executables were read")

        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            try:
                script(hook)
            except (ValueError, SystemExit, subprocess.CalledProcessError):
                pass
        self.assertEqual(found, ["fresh"] * len(programs))

    def test_guard_holes(self):
        for how in self.REDIRECTIONS:
            with self.redirected(how) as root:
                def script(hook):
                    with mock.patch.object(guard_holes, "run", hook), \
                         mock.patch.object(evaluate, "load_programs",
                                           return_value=[["p", "sprint", "", "", ""]]):
                        guard_holes.main([])
                self.assertRunsFresh(script, root, "GuardProbe")

    def test_mutation_study(self):
        for how in self.REDIRECTIONS:
            with self.redirected(how) as root:
                def script(hook):
                    with mock.patch.object(mutation_study, "make_plan", hook), \
                         mock.patch.object(sys, "argv", ["mutation_study.py", "--plan"]):
                        mutation_study.main()
                self.assertRunsFresh(script, root, "GuardProbe")

    def test_constraint_shapes(self):
        for how in self.REDIRECTIONS:
            with self.redirected(how) as root:
                def script(hook):
                    with mock.patch.multiple(
                            constraint_shapes, binary_input=hook,
                            DEFAULT_PROBE_BIN=self.executable(root, "ShapeProbe"),
                            DEFAULT_MAIN_BIN=self.executable(root, "Main")):
                        constraint_shapes.main(["--parity"])
                self.assertRunsFresh(script, root, "ShapeProbe", "Main")

    def test_certificate_search(self):
        # Both the search and the replay of saved results probe the legacy export's stubs.
        for mode in ([], ["--replay-only"]):
            for how in self.REDIRECTIONS:
                with self.redirected(how) as root:
                    built = self.executable(root, "ShapeProbe")

                    def script(hook):
                        def verify(*, probe_bin, **_):
                            self.assertEqual(probe_bin, built)
                            hook()

                        with mock.patch.object(constraint_shapes, "DEFAULT_PROBE_BIN", built), \
                             mock.patch.object(certificate_search, "probe_and_verify_stubs", verify):
                            certificate_search.main(["--verify-stubs", *mode])
                    with self.subTest(mode=mode):
                        self.assertRunsFresh(script, root, "ShapeProbe")

    def test_parity_tally(self):
        for how in self.REDIRECTIONS:
            with self.redirected(how) as root:
                def script(hook):
                    with mock.patch.object(parity_tally, "read_fixture_listing", hook), \
                         mock.patch.object(evaluate, "DEV_EXE", str(self.executable(root, "Main"))):
                        parity_tally.main([])
                self.assertRunsFresh(script, root, "CheckProgramFlags", "Main")

    def test_parity_tally_base_tree(self):
        for how in self.REDIRECTIONS:
            with self.redirected(how) as root:
                self.assertEqual([self.version(path) for path in parity_tally.build_base_tree(str(root))],
                                 ["fresh"] * 2)

    def test_search_faults(self):
        for mode, entry in (("--baseline", "run_baseline"),
                            ("--ablation-other-type", "run_ablation_other_type")):
            for how in self.REDIRECTIONS:
                with self.redirected(how) as root:
                    def script(hook):
                        with mock.patch.object(search_faults, entry, hook), \
                             mock.patch.object(sys, "argv", ["search_faults.py", mode]):
                            search_faults.main()
                    with self.subTest(mode=mode):
                        self.assertRunsFresh(script, root, "FaultProbe", "Main")

    def test_search_faults_patched_tree(self):
        for how in self.REDIRECTIONS:
            with self.redirected(how) as root:
                with mock.patch.object(search_faults, "extract_revision"):
                    built = search_faults.build_patched_binaries("a" * 40, None, root)
                self.assertEqual([self.version(path) for path in built[:2]], ["fresh"] * 2)

    def test_regenerate(self):
        for how in self.REDIRECTIONS:
            with self.redirected(how) as root:
                def script(hook):
                    with mock.patch.multiple(
                            regenerate, ROOT=root, commit=mock.DEFAULT, check_checkout=mock.DEFAULT,
                            check_versions=mock.DEFAULT, create_output=mock.DEFAULT), \
                         mock.patch.object(search_faults, "check_patches"), \
                         mock.patch.object(evaluate, "prepare_compiler"), \
                         mock.patch.object(regenerate, "subprocess", mock.Mock(
                             run=lambda cmd, **options: subprocess.run(cmd, **options)
                             if cmd[0] == "dune" else hook())):
                        regenerate.run(root.parent / "out", False, True, True)
                self.assertRunsFresh(script, root, "GuardProbe", "FaultProbe", "Main")

    def test_older_revisions(self):
        for how in self.REDIRECTIONS:
            with self.redirected(how) as root:
                scratch = root.parent / "scratch"
                scratch.mkdir()
                execute = subprocess.run

                def run(cmd, **options):
                    # In place of the archive of an older revision.
                    if cmd[0] == "tar":
                        shutil.copytree(root, cmd[-1], dirs_exist_ok=True)
                        Path(cmd[-1], "src/InvarGenT.ml").write_bytes(
                            b"  | Checker.Rejected {msg; loc; _} ->\n")
                        Path(cmd[-1], "src/dune").write_text("(executable (name Main) (modules Main Version))\n")
                        return None
                    return execute(cmd, **options)

                with mock.patch.object(pre_witness, "git"), mock.patch.object(subprocess, "run", run):
                    compiler = pre_witness.build_replay(scratch)
                self.assertEqual(self.version(compiler), "fresh")

    def test_the_measured_compiler(self):
        for how in self.REDIRECTIONS:
            with self.redirected(how) as root:
                build_dir = root / "_build" / evaluate.MEASURED_PROFILE
                exe = build_dir / "default/src/Main.exe"
                exe.parent.mkdir(parents=True)
                shutil.copy(self.executable(root, "Main"), exe)
                with mock.patch.multiple(evaluate, MEASURED_BUILD_DIR=str(build_dir), EXE=str(exe)), \
                     mock.patch.object(evaluate, "compiler_profile", return_value="release"):
                    evaluate.prepare_compiler()
                self.assertEqual(self.version(exe), "fresh")


class CheckerTimeoutTest(unittest.TestCase):
    def test_evaluate_and_entry_any_pass_checker_timeout_to_every_invargent_call(self):
        for configured, override, expected, answer_cap in (
            (None, None, "60000", 900),
            (1501, None, "1501", 198.012),
            (0, None, "0", 900),
            (1500, 35, "1500", 35),
        ):
            with self.subTest(check_timeout=configured, answer_timeout=override):
                invargent_cmds = []

                def fake_run_split(cmd, timeout, cwd=None, stdin=None):
                    if cmd[0] == evaluate.EXE:
                        rerun = "-horn_check_answer" in cmd or "-horn_model" in cmd
                        self.assertEqual(timeout, answer_cap if rerun else 180, cmd)
                        invargent_cmds.append(list(cmd))
                        if "-horn" in cmd:
                            horn_path = os.path.join(cwd, cmd[cmd.index("-horn") + 1])
                            with open(horn_path, "w", encoding="utf-8") as f:
                                f.write(SYNTHETIC_HORN_EXPORT)
                        if "-no_sig" not in cmd:
                            with open(os.path.join(cwd, "broader_guard.gadti"), "w", encoding="utf-8") as f:
                                f.write(SYNTHETIC_GADTI)
                        return 0, "", "", 0.01
                    return 0, "sat\n(define-fun pre_f ((n Int)) Bool true)\n", "", 0.01

                row = ["broader_guard", "sprint", "-prefer_guess", "", ""]
                args = types.SimpleNamespace(
                    infer_timeout=180,
                    answer_timeout=override,
                    chc_timeout=60,
                    check_timeout=configured,
                    entry="any",
                    export_only=False,
                    compiler=None,
                    keep=False,
                )
                with mock.patch.object(evaluate, "run_split", side_effect=fake_run_split):
                    res = evaluate.evaluate(row, args, ["spacer", "spacer_int"])

                self.assertEqual(res["invargent"], "accepts")
                self.assertEqual(res["flags"], "-prefer_guess")
                # Typing check + int export/answer + default answer + 2 default
                # model checks + 2 entry-any exports/answers + 2 entry-any model checks.
                self.assertEqual(len(invargent_cmds), 9)
                for cmd in invargent_cmds:
                    idx = cmd.index("-check_timeout")
                    self.assertEqual(cmd[idx + 1], expected, cmd)
                    self.assertIn("-prefer_guess", cmd)

    def test_checked_invargent_cmd_trailing_flags_follow_timeout(self):
        args = types.SimpleNamespace(check_timeout=45000)
        self.assertEqual(
            evaluate.checked_invargent_cmd(
                "inv", ["-horn", "f.smt2"], ["-full_annot"], "f.gadt", args,
                trailing_flags=["-no_check"],
            ),
            ["inv", "-no_verif", "-no_ml", "-horn", "f.smt2", "-full_annot",
             "-check_timeout", "45000", "-no_check", "f.gadt"],
        )

    def test_checked_invargent_cmd_preserves_exact_argvs(self):
        for configured_compiler, expected_compiler in (
            (None, evaluate.EXE),
            ("/custom/invargent", "/custom/invargent"),
        ):
            with self.subTest(compiler=configured_compiler):
                run_cmds = []
                export_cmds = []

                def fake_run(cmd, timeout, cwd=None, stdin=None):
                    run_cmds.append(list(cmd))
                    if "-horn" in cmd:
                        horn_path = os.path.join(cwd, cmd[cmd.index("-horn") + 1])
                        with open(horn_path, "w", encoding="utf-8") as f:
                            f.write(SYNTHETIC_HORN_EXPORT)
                    if "-no_sig" not in cmd:
                        with open(
                            os.path.join(cwd, "broader_guard.gadti"),
                            "w",
                            encoding="utf-8",
                        ) as f:
                            f.write(SYNTHETIC_GADTI)
                    return 0, "", 0.01

                def fake_export(cmd, path, res, args, work):
                    export_cmds.append(list(cmd))
                    with open(path, "w", encoding="utf-8") as f:
                        f.write(SYNTHETIC_HORN_EXPORT)
                    return "passes", "", True, 0.01

                def fake_run_split(cmd, timeout, cwd=None, stdin=None):
                    if cmd[0] == expected_compiler:
                        status, out, secs = fake_run(cmd, timeout, cwd, stdin)
                        return status, out, "", secs
                    return 0, "sat\n(define-fun pre_f ((n Int)) Bool true)\n", "", 0.01

                row = ["broader_guard", "sprint", "-prefer_guess", "", ""]
                args = types.SimpleNamespace(
                    infer_timeout=180,
                    chc_timeout=60,
                    check_timeout=1500,
                    entry="any",
                    export_only=False,
                    compiler=configured_compiler,
                    keep=False,
                )
                with mock.patch.object(evaluate, "run", side_effect=fake_run), \
                     mock.patch.object(evaluate, "export_and_check_answer", side_effect=fake_export), \
                     mock.patch.object(evaluate, "run_split", side_effect=fake_run_split):
                    res = evaluate.evaluate(row, args, ["spacer", "spacer_int"])

                self.assertEqual(res["invargent"], "accepts")
                self.assertEqual(run_cmds, [
                    [expected_compiler, "-no_verif", "-no_ml", "-horn",
                     "broader_guard.smt2", "-prefer_guess",
                     "-check_timeout", "1500", "broader_guard.gadt"],
                    [evaluate.EXE, "-no_verif", "-no_ml", "-no_sig",
                     "-horn_int", "-horn", "broader_guard.int.smt2",
                     "-horn_check_answer", "-prefer_guess",
                     "-check_timeout", "1500", "broader_guard.gadt"],
                    [evaluate.EXE, "-no_verif", "-no_ml", "-no_sig",
                     "-horn_check_answer", "-prefer_guess",
                     "-check_timeout", "1500", "broader_guard.gadt"],
                    [evaluate.EXE, "-no_verif", "-no_ml", "-no_sig",
                     "-horn_model", "spacer.model", "-prefer_guess",
                     "-check_timeout", "1500", "broader_guard.gadt"],
                    [evaluate.EXE, "-no_verif", "-no_ml", "-no_sig",
                     "-horn_model", "spacer_int.model", "-horn_int",
                     "-prefer_guess", "-check_timeout", "1500",
                     "broader_guard.gadt"],
                    [evaluate.EXE, "-no_verif", "-no_ml", "-no_sig",
                     "-horn_model", "any_spacer.model", "-horn_entry", "any",
                     "-prefer_guess", "-check_timeout", "1500",
                     "broader_guard.gadt"],
                    [evaluate.EXE, "-no_verif", "-no_ml", "-no_sig",
                     "-horn_model", "any_spacer_int.model", "-horn_entry", "any",
                     "-horn_int", "-prefer_guess", "-check_timeout", "1500",
                     "broader_guard.gadt"],
                ])
                self.assertEqual(export_cmds, [
                    [evaluate.EXE, "-no_verif", "-no_ml", "-no_sig",
                     "-horn_entry", "any", "-horn", "broader_guard.any.smt2",
                     "-horn_check_answer", "-prefer_guess",
                     "-check_timeout", "1500", "broader_guard.gadt"],
                    [evaluate.EXE, "-no_verif", "-no_ml", "-no_sig",
                     "-horn_entry", "any", "-horn_int", "-horn",
                     "broader_guard.any.int.smt2", "-horn_check_answer",
                     "-prefer_guess", "-check_timeout", "1500",
                     "broader_guard.gadt"],
                ])

        floor_cmds = []

        def fake_floor_run(cmd, timeout, cwd=None, stdin=None):
            floor_cmds.append(list(cmd))
            with open(os.path.join(cwd, "liquid_bcopy.gadti"), "w", encoding="utf-8") as f:
                f.write("val f : Integer 0\n")
            return 0, "", 0.01

        with mock.patch.object(evaluate, "run", side_effect=fake_floor_run):
            floor_division.run_one(
                "liquid_bcopy", ["-prefer_guess"], "let x = 0\n", 180, check_timeout=2500
            )
        self.assertEqual(floor_cmds, [[
            evaluate.EXE, "-no_verif", "-no_ml", "-prefer_guess",
            "-check_timeout", "2500", "liquid_bcopy.gadt",
        ]])

    def test_solve_keeps_stderr_out_of_model_file(self):
        # Strict SMT-LIB model lexing (#330) rejects non-SMT-LIB stderr
        # diagnostics if appended to the .model file; write stdout alone to
        # .model and retain stderr separately.
        with tempfile.TemporaryDirectory(
            prefix="invargent-solver-stderr-", dir=temp_parent()
        ) as work:
            horn = os.path.join(work, "p.smt2")
            with open(horn, "w", encoding="utf-8") as f:
                f.write("(set-logic HORN)\n(check-sat)\n")
            model_stdout = "sat\n(\n  (define-fun pre_f ((n Int)) Bool true)\n)\n"
            diag_stderr = "Warning: solver diagnostic on stderr\n"
            seen_model = []

            def fake_run_split(cmd, timeout, cwd=None, stdin=None):
                if cmd[0] == evaluate.EXE:
                    model_file = os.path.join(cwd, cmd[cmd.index("-horn_model") + 1])
                    seen_model.append(read_text(model_file))
                    return 0, "", "", 0.01
                return 0, model_stdout, diag_stderr, 0.02

            res = {}
            st = {"predicates": 1, "queries": 1, "existential": 0, "quantified": 0}
            args = types.SimpleNamespace(
                chc_timeout=60, infer_timeout=60, check_timeout=60000
            )
            with mock.patch.object(evaluate, "run_split", side_effect=fake_run_split):
                evaluate.solve(
                    res, "", [], st, horn, None, ["spacer"], [], "p.gadt", work, args
                )

            self.assertEqual(res["spacer"], "sat")
            self.assertEqual(res["spacer_model"], "passes")
            self.assertEqual(seen_model, [model_stdout])
            self.assertEqual(read_text(os.path.join(work, "spacer.model")), model_stdout)
            self.assertEqual(read_text(os.path.join(work, "spacer.stderr")), diag_stderr)

    def test_cli_check_timeout_provenance_and_manifest_flags(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-check-timeout-cli-", dir=temp_parent()
        ) as scratch:
            cases = [
                ("default", [], 180, "60000 (60 s)", "900"),
                ("ms", ["--check-timeout", "1501", "--infer-timeout", "20"],
                 20, "1501 ms", "38.012"),
                ("zero", ["--check-timeout", "0"], 180, "0 (resource limit alone)", "900"),
                ("answer", ["--answer-timeout", "55"], 180, "60000 (60 s)", "55"),
            ]
            for label, extra, infer_cap, checker_cap, answer_cap in cases:
                with self.subTest(label=label):
                    out = os.path.join(scratch, label)
                    proc = run_evaluate([
                        "--no-build", "--jobs", "1", "--solvers", "",
                        "--out", out,
                    ] + extra + ["broader_guard"])
                    self.assertEqual(proc.returncode, 0, proc.stderr)
                    header, _, rows = evaluate.read_csv_with_header(
                        os.path.join(out, "results.csv")
                    )
                    meta = evaluate.parse_header_meta(header)
                    expected_limits = (
                        f"InvarGenT {infer_cap} s per program, checker -check_timeout {checker_cap}, "
                        f"Horn answer and model checks {answer_cap} s per run, each CHC solver 60 s"
                    )
                    self.assertEqual(meta["limits"], expected_limits)
                    self.assertEqual(rows[0]["flags"], "")
                    self.assertIn(
                        "- limits: " + expected_limits,
                        read_text(os.path.join(out, "results.md")),
                    )
                    self.assertIn(
                        "limits: " + expected_limits,
                        read_text(os.path.join(out, "toolchain.txt")).splitlines(),
                    )

    def test_floor_division_passes_checker_timeout_and_records_limits(self):
        recorded = []

        def fake_run(cmd, timeout, cwd=None, stdin=None):
            recorded.append(list(cmd))
            with open(os.path.join(cwd, "liquid_bcopy.gadti"), "w", encoding="utf-8") as f:
                f.write("val f : Integer 0\n")
            return 0, "", 0.01

        with mock.patch.object(evaluate, "run", side_effect=fake_run):
            floor_division.run_one("liquid_bcopy", ["-prefer_guess"], "let x = 0\n", 180)
            floor_division.run_one(
                "liquid_bcopy", ["-prefer_guess"], "let x = 0\n", 180, check_timeout=2500
            )
            floor_division.run_one(
                "liquid_bcopy", [], "let x = 0\n", 180, check_timeout=0
            )
        self.assertEqual(len(recorded), 3)
        for cmd, expected in zip(recorded, ("60000", "2500", "0")):
            idx = cmd.index("-check_timeout")
            self.assertEqual(cmd[idx + 1], expected, cmd)

        with tempfile.TemporaryDirectory(
            prefix="invargent-floor-timeout-", dir=temp_parent()
        ) as scratch:
            out = os.path.join(scratch, "custom")
            proc = run_floor([
                "--no-build", "--check-timeout", "2500", "--out", out, "liquid_bcopy",
            ])
            self.assertEqual(proc.returncode, 0, proc.stderr)
            header, _, rows = evaluate.read_csv_with_header(
                os.path.join(out, "floor_division.csv")
            )
            meta = evaluate.parse_header_meta(header)
            expected = "InvarGenT 180 s per program, checker -check_timeout 2500 ms"
            self.assertEqual(meta["limits"], expected)
            self.assertEqual(rows[0]["flags"], "")
            self.assertIn("- limits: " + expected, read_text(os.path.join(out, "floor_division.md")))

            neg_out = os.path.join(scratch, "neg")
            neg = run_floor(["--no-build", "--check-timeout", "-1", "--out", neg_out, "liquid_bcopy"])
            self.assertNotEqual(neg.returncode, 0)
            self.assertIn("--check-timeout must be non-negative", neg.stderr)
            self.assertFalse(os.path.exists(neg_out))

    def test_non_checker_modes_and_negative_check_timeout_rejected(self):
        # Ablation and recheck run with -no_check and never pass -check_timeout.
        seen_cmds = []

        def fake_run(cmd, timeout, cwd=None, stdin=None):
            seen_cmds.append(list(cmd))
            with open(os.path.join(cwd, "broader_guard.gadti"), "w", encoding="utf-8") as f:
                f.write("val f : Integer 0\n")
            return 0, "", "Strategies reached: \n", 0.01

        with mock.patch.object(evaluate, "run_split", side_effect=fake_run):
            evaluate.infer_alone(
                ["broader_guard", "sprint", "", "", ""],
                types.SimpleNamespace(infer_timeout=180, compiler=None, keep=False),
                [],
                b"let x = 0\n",
            )
        self.assertEqual(len(seen_cmds), 1)
        self.assertIn("-no_check", seen_cmds[0])
        self.assertNotIn("-check_timeout", seen_cmds[0])

        with tempfile.TemporaryDirectory(
            prefix="invargent-check-timeout-reject-", dir=temp_parent()
        ) as scratch:
            cases = [
                ("ablation", ["--ablation", "--check-timeout", "60000", "broader_guard"],
                 "--check-timeout cannot be used with ablation, reached-only, or render modes"),
                ("ablation_full", ["--ablation-full", "--check-timeout", "60000", "broader_guard"],
                 "--check-timeout cannot be used with ablation, reached-only, or render modes"),
                ("recheck", ["--recheck", "--check-timeout", "60000"],
                 "--check-timeout cannot be used with ablation, reached-only, or render modes"),
                ("ablation_render", ["--ablation-render", "--check-timeout", "60000"],
                 "--check-timeout cannot be used with ablation, reached-only, or render modes"),
                ("reached_only", ["--reached-only", "--check-timeout", "60000", "broader_guard"],
                 "--check-timeout cannot be used with ablation, reached-only, or render modes"),
                ("entry_any_render", ["--entry-any-render", "--check-timeout", "60000"],
                 "--check-timeout cannot be used with ablation, reached-only, or render modes"),
                ("negative_default", ["--no-build", "--solvers", "", "--check-timeout", "-1", "broader_guard"],
                 "--check-timeout must be non-negative"),
                ("negative_entry_any", ["--no-build", "--entry", "any", "--check-timeout", "-1", "broader_guard"],
                 "--check-timeout must be non-negative"),
                ("negative_export_only", ["--no-build", "--export-only", "--check-timeout", "-1", "broader_guard"],
                 "--check-timeout must be non-negative"),
            ]
            for label, extra, expected_err in cases:
                with self.subTest(label=label):
                    out = os.path.join(scratch, label)
                    proc = run_evaluate(["--out", out] + extra)
                    self.assertNotEqual(proc.returncode, 0, label)
                    self.assertIn(expected_err, proc.stderr, label)
                    self.assertFalse(os.path.exists(out), label)

    def test_limits_in_seconds_must_be_positive(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-time-limit-reject-", dir=temp_parent()
        ) as scratch:
            out = os.path.join(scratch, "out")
            for run, mode, flag in (
                (run_evaluate, [], "--infer-timeout"),
                (run_evaluate, [], "--chc-timeout"),
                (run_evaluate, [], "--answer-timeout"),
                (run_evaluate, ["--round-trip"], "--verify-timeout"),
                (run_floor, [], "--infer-timeout"),
            ):
                for value in ("-1", "0"):
                    with self.subTest(run=run.__name__, flag=flag, value=value):
                        proc = run(["--no-build", "--out", out, *mode, f"{flag}={value}",
                                    "liquid_bcopy"])
                        self.assertEqual(proc.returncode, 2, proc.stderr)
                        self.assertIn(
                            f"argument {flag}: not a positive whole number of seconds: {value!r}",
                            proc.stderr,
                        )
                        self.assertFalse(os.path.exists(out))


class BudgetHintsTest(unittest.TestCase):
    def test_allowlist_matches_driver_source(self):
        driver_src = read_text(os.path.join(ROOT, "src", "InvarGenT.ml"))
        found = re.findall(
            r"Perhaps increase the (-[a-z][a-z0-9_]*) parameter", driver_src
        )
        self.assertEqual(tuple(found), evaluate.BUDGET_HINT_FLAGS)

    def test_extract_budget_hints_forms_and_fail_closed(self):
        for flag in evaluate.BUDGET_HINT_FLAGS:
            if flag == "-iterations_timeout":
                line = (
                    "Perhaps increase the -iterations_timeout parameter or try one "
                    "of the options: -more_existential, -prefer_guess, "
                    "-prefer_bound_to_local."
                )
            else:
                line = f"Perhaps increase the {flag} parameter."
            with self.subTest(flag=flag):
                self.assertEqual(evaluate.extract_budget_hints(line + "\n"), [flag])

        multi = (
            'File "binary_plus_harder.gadt", line 10, characters 0-12:\n'
            "No answer in num: numerical abduction failed\n\n"
            "To allow unreachable branches, try -allow_dead_code.\n"
            "Perhaps increase the -num_abduction_timeout parameter.\n"
            "Perhaps increase the -num_abduction_candidates parameter.\n"
            "Perhaps increase the -num_abduction_timeout parameter.\n"
            "Perhaps increase the -num_abduction_fail parameter.\n"
            "Perhaps some definition is used with requirements on\n"
            "its inferred postcondition not warranted by the definition.\n"
            "Strategies reached: affine_retry,fixed_for_retry\n"
        )
        self.assertEqual(
            evaluate.extract_budget_hints(multi),
            [
                "-num_abduction_timeout",
                "-num_abduction_candidates",
                "-num_abduction_fail",
            ],
        )

        self.assertEqual(
            evaluate.extract_budget_hints(
                "  Perhaps increase the -num_search_rows parameter.\n"
            ),
            ["-num_search_rows"],
        )

        non_budget = (
            "No answer in num: numerical abduction failed\n"
            "To allow unreachable branches, try -allow_dead_code.\n"
            "To skip this check, use -no_check.\n"
            "Perhaps some definition is used with requirements on its inferred postcondition.\n"
            "Note: Perhaps increase the -num_search_rows parameter.\n"
            "Strategies reached: combined_guards\n"
        )
        self.assertEqual(evaluate.extract_budget_hints(non_budget), [])

        for bad_line, expected_err in (
            ("Perhaps increase the -unknown_budget parameter.\n", "unknown budget hint parameter"),
            ("Perhaps increase the timeout.\n", "unrecognized budget hint line"),
            ("Perhaps increase the -num_search_rows parameter\n", "unrecognized budget hint line"),
            (
                "Perhaps increase the -iterations_timeout parameter or try one of the options: -foo\n",
                "unrecognized budget hint line",
            ),
        ):
            with self.subTest(bad_line=bad_line):
                with self.assertRaisesRegex(ValueError, expected_err):
                    evaluate.extract_budget_hints(bad_line)

    def test_infer_alone_and_write_ablation_record_multiple_hints(self):
        row = ["binary_plus_harder", "gadt", "", "", ""]
        args = types.SimpleNamespace(infer_timeout=180, jobs=1, ablation_full=False, compiler=None, keep=False)

        def fake_run(cmd, timeout, cwd=None, stdin=None):
            if "-disable" not in cmd:
                with open(os.path.join(cwd, "binary_plus_harder.gadti"), "w", encoding="utf-8") as f:
                    f.write("val plus : Integer 0\n")
                return 0, "", "Strategies reached: fixed_for_retry\n", 0.12
            disabled = cmd[cmd.index("-disable") + 1]
            if disabled == "fixed_for_retry":
                return (
                    2, "",
                    "No answer in num: numerical abduction failed\n"
                    "Perhaps increase the -num_abduction_timeout parameter.\n"
                    "Perhaps increase the -num_abduction_candidates parameter.\n"
                    "Perhaps increase the -num_abduction_fail parameter.\n"
                    "Strategies reached: fixed_for_retry\n",
                    0.34,
                )
            return (
                2, "",
                "No answer in num: numerical abduction failed\n"
                "Strategies reached: fixed_for_retry\n",
                0.20,
            )

        with mock.patch.object(evaluate, "run_split", side_effect=fake_run):
            base_res = evaluate.infer_alone(row, args, [], b"let x = 0\n")
            budget_rej = evaluate.infer_alone(row, args, ["fixed_for_retry"], b"let x = 0\n")
            plain_rej = evaluate.infer_alone(row, args, ["all"], b"let x = 0\n")

        self.assertEqual(base_res["verdict"], "accepts")
        self.assertEqual(base_res["budget_hints"], [])
        self.assertEqual(budget_rej["verdict"], "rejects")
        self.assertEqual(budget_rej["detail"], "No answer in num: numerical abduction failed")
        self.assertEqual(
            budget_rej["budget_hints"],
            [
                "-num_abduction_timeout",
                "-num_abduction_candidates",
                "-num_abduction_fail",
            ],
        )
        self.assertEqual(plain_rej["verdict"], "rejects")
        self.assertEqual(plain_rej["detail"], "No answer in num: numerical abduction failed")
        self.assertEqual(plain_rej["budget_hints"], [])

        # Timeout and signal-killed runs record no budget hints.
        with mock.patch.object(
            evaluate, "run_split",
            return_value=(None, "", "Perhaps increase the -num_search_rows parameter.\n", 180.0)
        ):
            timed_out = evaluate.infer_alone(row, args, [], b"let x = 0\n")
        self.assertEqual(timed_out["verdict"], "timeout")
        self.assertEqual(timed_out["budget_hints"], [])

        with mock.patch.object(evaluate, "run_split", return_value=(-9, "", "", 1.0)):
            killed = evaluate.infer_alone(row, args, [], b"let x = 0\n")
        self.assertEqual(killed["verdict"], "killed")
        self.assertEqual(killed["budget_hints"], [])

        with tempfile.TemporaryDirectory(
            prefix="invargent-budget-hints-csv-", dir=temp_parent()
        ) as out:
            args.out = out
            tc = [
                "date: 2026-12-09T00:00:00",
                "invargent: deadbeef",
                "compiler_sha256: " + "a" * 64,
                "ocaml: 5.5.1",
                "z3: Z3 version 5.4.1 - 64 bit",
                "box: test-box",
                "machine: test",
            ]
            cells = {
                ("binary_plus_harder", "fixed_for_retry"): ("rejects", budget_rej),
                ("binary_plus_harder", "all"): ("rejects", plain_rej),
            }
            stderr_buf = io.StringIO()
            with contextlib.redirect_stderr(stderr_buf):
                evaluate.write_ablation(
                    [row],
                    ["fixed_for_retry"],
                    {"binary_plus_harder": base_res},
                    cells,
                    args,
                    tc,
                    hashes={"binary_plus_harder": "h_bph"},
                )
            _, fields, records = evaluate.read_csv_with_header(
                os.path.join(out, "ablation.csv"), strict=True
            )
            self.assertEqual(fields, list(evaluate.ABLATION_REQUIRED_COLS))
            by_strat = {r["strategy"]: r for r in records}
            self.assertEqual(by_strat["none"]["budget_hints"], "")
            self.assertEqual(
                by_strat["fixed_for_retry"]["budget_hints"],
                "-num_abduction_timeout,-num_abduction_candidates,-num_abduction_fail",
            )
            self.assertEqual(
                by_strat["fixed_for_retry"]["detail"],
                "No answer in num: numerical abduction failed",
            )
            self.assertEqual(by_strat["all"]["budget_hints"], "")

    def test_ablation_automatic_retry_preserves_budget_hints(self):
        # When a parallel run times out and the automatic serial retry rejects
        # with budget hints, ablation.csv keeps the retry's detail and hints.
        rows = [["binary_plus_harder", "gadt", "", "", ""]]
        calls = {}

        def fake_infer_alone(row, args, disable, source_bytes):
            key = tuple(disable)
            calls[key] = calls.get(key, 0) + 1
            if not disable:
                return {
                    "verdict": "accepts", "time": 0.10, "signature": "val f : Integer 0",
                    "reached": ["fixed_for_retry"], "detail": "", "budget_hints": [],
                }
            if disable == ["fixed_for_retry"] and calls[key] == 1:
                return {
                    "verdict": "timeout", "time": 180.0, "signature": None,
                    "reached": None, "detail": "", "budget_hints": [],
                }
            if disable == ["all"] and calls[key] == 1:
                return {
                    "verdict": "killed", "time": 2.0, "signature": None,
                    "reached": None, "detail": "signal 9", "budget_hints": [],
                }
            return {
                "verdict": "rejects", "time": 0.40, "signature": None,
                "reached": ["fixed_for_retry"],
                "detail": "No answer in num: numerical abduction failed",
                "budget_hints": [
                    "-num_abduction_timeout",
                    "-num_abduction_candidates",
                    "-num_abduction_fail",
                ],
            }

        with tempfile.TemporaryDirectory(
            prefix="invargent-ablation-retry-hints-", dir=temp_parent()
        ) as out:
            args = types.SimpleNamespace(
                infer_timeout=180, jobs=1, out=out, ablation_full=False, compiler=None
            )
            tc = [
                "date: 2026-12-09T00:00:00",
                "invargent: deadbeef",
                "compiler_sha256: " + "a" * 64,
                "ocaml: 5.5.1",
                "z3: Z3 version 5.4.1 - 64 bit",
                "box: test-box",
                "machine: test",
            ]
            stderr_buf = io.StringIO()
            with mock.patch.object(
                evaluate, "strategies", return_value=["fixed_for_retry"]
            ), mock.patch.object(
                evaluate, "read_fixture",
                side_effect=lambda name: (name.encode("utf-8"), "h_" + name),
            ), mock.patch.object(
                evaluate, "infer_alone", side_effect=fake_infer_alone
            ), contextlib.redirect_stderr(stderr_buf):
                evaluate.ablation(rows, args, tc)

            _, _, records = evaluate.read_csv_with_header(
                os.path.join(out, "ablation.csv"), strict=True
            )
            by_strat = {r["strategy"]: r for r in records}
            retry_row = by_strat["fixed_for_retry"]
            self.assertEqual(retry_row["outcome"], "unstable (timeout, then rejects)")
            self.assertEqual(
                retry_row["detail"], "No answer in num: numerical abduction failed"
            )
            self.assertEqual(
                retry_row["budget_hints"],
                "-num_abduction_timeout,-num_abduction_candidates,-num_abduction_fail",
            )
            killed_row = by_strat["all"]
            self.assertEqual(killed_row["outcome"], "unstable (killed, then rejects)")
            self.assertEqual(killed_row["detail"], "signal 9")
            self.assertEqual(
                killed_row["budget_hints"],
                "-num_abduction_timeout,-num_abduction_candidates,-num_abduction_fail",
            )

    def test_ablation_and_recheck_live_budget_hints(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-live-budget-hints-", dir=temp_parent()
        ) as out:
            proc = run_evaluate([
                "--no-build", "--ablation", "--jobs", "2", "--out", out,
                "broader_guard", "non_pointwise_vary",
            ])
            self.assertEqual(proc.returncode, 0, proc.stderr)
            csv_path = os.path.join(out, "ablation.csv")
            md_path = os.path.join(out, "ablation.md")
            hdr, fields, rows = evaluate.read_csv_with_header(csv_path, strict=True)
            self.assertIn("budget_hints", fields)
            by_key = {(r["program"], r["strategy"]): r for r in rows}

            # non_pointwise_vary rejects with -term_abduction_timeout on both
            # its baseline (`none`) row and its strategy rows.
            npv_base = by_key[("non_pointwise_vary", "none")]
            self.assertEqual(npv_base["outcome"], "rejects")
            self.assertEqual(npv_base["budget_hints"], "-term_abduction_timeout")
            npv_all = by_key[("non_pointwise_vary", "all")]
            self.assertEqual(npv_all["outcome"], "same")
            self.assertEqual(npv_all["detail"], "No answer in type: term abduction failed")
            self.assertEqual(npv_all["budget_hints"], "-term_abduction_timeout")

            # broader_guard accepts on baseline and rejects without any budget
            # hint when combined_guards is disabled.
            self.assertEqual(by_key[("broader_guard", "none")]["outcome"], "accepts")
            self.assertEqual(by_key[("broader_guard", "none")]["budget_hints"], "")
            bg_off = by_key[("broader_guard", "combined_guards")]
            self.assertEqual(bg_off["outcome"], "rejects")
            self.assertEqual(bg_off["budget_hints"], "")

            # --recheck on a timed-out strategy cell restores detail and budget_hints,
            # while preserving untouched rows' budget_hints.
            rec_cell_dir = os.path.join(out, "recheck_cell")
            os.makedirs(rec_cell_dir)
            mutated = []
            for r in rows:
                r = dict(r)
                if r["program"] == "non_pointwise_vary" and r["strategy"] == "all":
                    r["outcome"] = "timeout"
                    r["detail"] = ""
                    r["budget_hints"] = ""
                mutated.append(r)
            rec_cell_csv = os.path.join(rec_cell_dir, "ablation.csv")
            with open(rec_cell_csv, "w", newline="") as f:
                for line in hdr:
                    f.write("# " + line + "\n")
                w = csv.DictWriter(f, fieldnames=fields, extrasaction="ignore")
                w.writeheader()
                w.writerows(mutated)
            shutil.copy(md_path, os.path.join(rec_cell_dir, "ablation.md"))
            recheck1 = run_evaluate(["--no-build", "--recheck", "--out", rec_cell_dir])
            self.assertEqual(recheck1.returncode, 0, recheck1.stderr)
            _, rec1_fields, rec1_rows = evaluate.read_csv_with_header(rec_cell_csv, strict=True)
            self.assertIn("budget_hints", rec1_fields)
            rec1_by_key = {(r["program"], r["strategy"]): r for r in rec1_rows}
            self.assertEqual(
                rec1_by_key[("non_pointwise_vary", "all")]["first_outcome"], "timeout"
            )
            self.assertEqual(rec1_by_key[("non_pointwise_vary", "all")]["outcome"], "same")
            self.assertEqual(
                rec1_by_key[("non_pointwise_vary", "all")]["detail"],
                "No answer in type: term abduction failed",
            )
            self.assertEqual(
                rec1_by_key[("non_pointwise_vary", "all")]["budget_hints"],
                "-term_abduction_timeout",
            )
            self.assertEqual(
                rec1_by_key[("non_pointwise_vary", "none")]["budget_hints"],
                "-term_abduction_timeout",
            )
            self.assertEqual(
                rec1_by_key[("broader_guard", "combined_guards")]["budget_hints"], ""
            )

            # --recheck recovering a timed-out baseline restores budget_hints on
            # both the baseline row and every newly inserted strategy row.
            rec_base_dir = os.path.join(out, "recheck_base")
            os.makedirs(rec_base_dir)
            base_only = []
            for r in rows:
                r = dict(r)
                if r["program"] == "non_pointwise_vary":
                    if r["strategy"] == "none":
                        r["outcome"] = "timeout"
                        r["baseline"] = "timeout"
                        r["detail"] = "reached: unknown"
                        r["budget_hints"] = ""
                        base_only.append(r)
                else:
                    base_only.append(r)
            rec_base_csv = os.path.join(rec_base_dir, "ablation.csv")
            with open(rec_base_csv, "w", newline="") as f:
                for line in hdr:
                    f.write("# " + line + "\n")
                w = csv.DictWriter(f, fieldnames=fields, extrasaction="ignore")
                w.writeheader()
                w.writerows(base_only)
            shutil.copy(md_path, os.path.join(rec_base_dir, "ablation.md"))
            recheck2 = run_evaluate(["--no-build", "--recheck", "--out", rec_base_dir])
            self.assertEqual(recheck2.returncode, 0, recheck2.stderr)
            _, _, rec2_rows = evaluate.read_csv_with_header(rec_base_csv, strict=True)
            rec2_by_key = {(r["program"], r["strategy"]): r for r in rec2_rows}
            self.assertEqual(
                rec2_by_key[("non_pointwise_vary", "none")]["budget_hints"],
                "-term_abduction_timeout",
            )
            self.assertEqual(
                rec2_by_key[("non_pointwise_vary", "all")]["first_outcome"], "not run"
            )
            self.assertEqual(
                rec2_by_key[("non_pointwise_vary", "all")]["budget_hints"],
                "-term_abduction_timeout",
            )

            # Negative control: --recheck refuses an ablation.csv missing budget_hints.
            missing_dir = os.path.join(out, "missing_col")
            os.makedirs(missing_dir)
            trimmed_fields = [c for c in fields if c != "budget_hints"]
            missing_csv = os.path.join(missing_dir, "ablation.csv")
            with open(missing_csv, "w", newline="") as f:
                for line in hdr:
                    f.write("# " + line + "\n")
                w = csv.DictWriter(f, fieldnames=trimmed_fields, extrasaction="ignore")
                w.writeheader()
                w.writerows(rows)
            shutil.copy(md_path, os.path.join(missing_dir, "ablation.md"))
            before_csv = read_text(missing_csv)
            res_missing = run_evaluate(["--no-build", "--recheck", "--out", missing_dir])
            self.assertNotEqual(res_missing.returncode, 0)
            self.assertIn("missing CSV columns: budget_hints", res_missing.stderr)
            self.assertEqual(read_text(missing_csv), before_csv)


@contextlib.contextmanager
def suite_checkout():
    # The real CLI and the in-process reader must see the same Git state,
    # independent of edits in the checkout running the tests.
    with _temp_git_repo({"src/Main.ml": "(* clean *)"}) as (repo, _, _, write):
        with mock.patch.dict(os.environ, GIT_DIR=os.path.join(repo, ".git"), GIT_WORK_TREE=repo):
            yield write


class ParityTallyTest(unittest.TestCase):
    def test_load_fixtures_reads_default_paths_at_call_time(self):
        with tempfile.TemporaryDirectory(dir=temp_parent()) as scratch:
            flags, suite, manifest = (
                Path(scratch) / name for name in ("check-flags", "suite.ml", "programs.tsv")
            )
            suite.touch()
            manifest.touch()
            flags.write_text(
                f"#!{sys.executable}\n"
                "import sys\n"
                f"if sys.argv[1:] != {['--list', str(suite), str(manifest)]!r}:\n"
                "    sys.exit('unexpected fixture paths')\n"
                "print('program\tin_suite\tin_manifest\tflags\texpected_rejection\tmust_decide')\n"
                "print('default_paths\tactive\t1\t\t\t0')\n",
                encoding="utf-8",
            )
            flags.chmod(0o755)
            with mock.patch.multiple(
                parity_tally, CHECK_FLAGS_EXE=str(flags),
                FIXTURE_REGISTRY=str(suite), MANIFEST_PATH=str(manifest),
            ):
                rows = parity_tally.load_fixtures()
            self.assertEqual(len(rows), 1, "expected the patched fixture listing")
            self.assertEqual(rows[0]["program"], "default_paths")

    def test_classify_suite_refuses_incomplete_evidence(self):
        with tempfile.TemporaryDirectory(dir=temp_parent()) as scratch:
            old, new, annotations, out = (
                os.path.join(scratch, name) for name in ("old", "new", "notes", "out")
            )
            case = "InvarGenT:0:Fixture:0:#93: caller"
            worker = "2026-12-10T13:00:00+00:00 test#"

            def write(path, value):
                with open(path, "w", encoding="utf-8") as stream:
                    stream.write(value)

            def summary(status, failures):
                return (
                    f"{worker}01 E: Test {case} exited with an error.\n"
                    f"{worker}00 I: Summary:\n"
                    f"{worker}00 {status}\n"
                    + "".join(f"{worker}00 I: {name}: {count}.\n" for name, count in (
                        ("Cases", 1), ("Tried", 1), ("Failures", failures),
                        ("Errors", 0), ("Skip", 0), ("Todo", 0), ("Timeout", 0),
                    ))
                )

            passed = summary(f"I: Test {case} is successful.", 0)
            failed = summary(f"E: Test {case} has failed.", 1)
            header = "case\tclassification\tevidence\n"
            write(old, passed)
            write(new, failed)
            write(annotations, header + f"{case}\tmissing piece\tExample evidence.\n")
            command = [sys.executable, PARITY_TALLY_PY, "classify-suite",
                       old, new, annotations, "--out", out]

            def run():
                return subprocess.run(command, capture_output=True, text=True)

            result = run()
            self.assertEqual(result.returncode, 0, result.stderr)
            expected = read_text(out)
            self.assertIn(f"{case},pass,failure,missing piece,Example evidence.", expected)
            write(annotations, header)
            result = run()
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn(f"missing: {case}", result.stderr)
            write(annotations, header + f"{case}\tmissing piece\tExample evidence.\n")
            write(new, passed)
            result = run()
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn(f"stale: {case}", result.stderr)
            write(new, failed.replace(case, case + " renamed"))
            result = run()
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn("different case paths", result.stderr)
            write(new, failed.rsplit("\n", 2)[0])
            result = run()
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn("incomplete or unsupported OUnit summary", result.stderr)
            self.assertEqual(read_text(out), expected)

    def test_check_program_flags_list_mode_and_negative_controls(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-check-flags-list-", dir=temp_parent()
        ) as scratch:
            ml = os.path.join(scratch, "suite.ml")
            tsv = os.path.join(scratch, "programs.tsv")

            def run_list(ml_src, tsv_src):
                with open(ml, "w", encoding="utf-8") as f:
                    f.write(ml_src)
                with open(tsv, "w", encoding="utf-8") as f:
                    f.write(tsv_src)
                return subprocess.run(
                    [CHECK_FLAGS_EXE, "--list", ml, tsv],
                    cwd=ROOT,
                    capture_output=True,
                    text=True,
                    timeout=30,
                )

            ok_ml = (
                'let expected_rejections : (string * string) list = [\n'
                '  "prog_exact", "#147";\n'
                ']\n'
                'let must_decide = ["prog_md"]\n'
                'let fixtures = [\n'
                '  fixture ~prefer_guess:true "prog";\n'
                '  fixture ~case_name:"prog_annotated" ~test_annot:true ~prefer_guess:true "prog";\n'
                '  fixture ~prefer_guess:true "prog_exact";\n'
                '  fixture "prog_md";\n'
                '  fixture ~todo_reason:"known" "prog_todo";\n'
                ']\n'
            )
            ok_tsv = (
                "prog\tdsolve\t-prefer_guess\t\t\n"
                "prog_md\tsprint\t\t\t\n"
                "manifest_only\tgadt\t\t\t\n"
            )
            res = run_list(ok_ml, ok_tsv)
            self.assertEqual(res.returncode, 0, res.stderr)
            rows = parity_tally.parse_fixture_listing(res.stdout)
            by_name = {r["program"]: r for r in rows}
            self.assertEqual(
                set(by_name),
                {"manifest_only", "prog", "prog_exact", "prog_md", "prog_todo"},
            )
            self.assertEqual(by_name["prog"]["in_suite"], "active")
            self.assertEqual(by_name["prog"]["in_manifest"], "1")
            self.assertEqual(by_name["prog"]["flags"], "-prefer_guess")
            self.assertEqual(by_name["prog_exact"]["in_manifest"], "0")
            self.assertEqual(by_name["prog_exact"]["expected_rejection"], "#147")
            self.assertEqual(by_name["prog_md"]["must_decide"], "1")
            self.assertEqual(by_name["prog_todo"]["in_suite"], "todo")
            self.assertEqual(by_name["manifest_only"]["in_suite"], "none")
            self.assertEqual(by_name["manifest_only"]["in_manifest"], "1")

            # Scope filtering on the parsed listing.
            self.assertEqual(
                [r["program"] for r in parity_tally.select_fixtures(rows, scope="suite")],
                ["prog", "prog_exact", "prog_md"],
            )
            self.assertEqual(
                [r["program"] for r in parity_tally.select_fixtures(rows, scope="manifest")],
                ["manifest_only", "prog", "prog_md"],
            )

            # Negative control: missing expected_rejections fails --list.
            no_er = ok_ml.replace("expected_rejections", "other_list")
            bad = run_list(no_er, ok_tsv)
            self.assertNotEqual(bad.returncode, 0)
            self.assertIn("missing expected_rejections", bad.stderr)

            # Negative control: expected_rejections entry absent from the registry fails.
            dangling = ok_ml.replace('"prog_exact", "#147"', '"ghost_exact", "#147"')
            bad2 = run_list(dangling, ok_tsv)
            self.assertNotEqual(bad2.returncode, 0)
            self.assertIn("not in fixtures", bad2.stderr)

            for malformed, message in (
                (ok_ml.replace('"prog_exact", "#147"', '"prog_exact", "#147"; "prog_exact", "#148"'),
                 "duplicate expected_rejections entry prog_exact"),
                (ok_ml.replace('["prog_md"]', '["prog_md"; "prog_md"]'),
                 "duplicate must_decide entry prog_md"),
                (ok_ml.replace('["prog_md"]', '["manifest_only"]'),
                 "must_decide entry not in fixtures: manifest_only"),
                (ok_ml.replace('"prog_exact", "#147"', '"prog_exact", ""'),
                 "empty expected_rejections issue for prog_exact"),
                (ok_ml.replace('~todo_reason:"known"', '~todo_reason:reason'),
                 "expected a string literal"),
                (ok_ml.replace('fixture "prog_md"', 'make_fixture "prog_md"'),
                 "expected a direct fixture application"),
                (ok_ml.replace('~case_name:"prog_annotated" ', ''),
                 "duplicate fixture case: prog"),
            ):
                with self.subTest(message=message):
                    refused = run_list(malformed, ok_tsv)
                    self.assertNotEqual(refused.returncode, 0)
                    self.assertIn(message, refused.stderr)

            def listing(registry):
                Path(ml).write_text(registry, encoding="utf-8")
                Path(tsv).write_text(ok_tsv, encoding="utf-8")
                return parity_tally.read_fixture_listing(CHECK_FLAGS_EXE, ml, tsv)

            def digest(registry):
                return listing(registry)[1]

            original_digest = digest(ok_ml)
            self.assertEqual(original_digest, hashlib.sha256(res.stdout.encode("utf-8")).hexdigest())
            self.assertEqual(original_digest, digest(ok_ml + 'let unrelated = "changed"\n'))
            self.assertNotEqual(original_digest, digest(ok_ml.replace('"#147"', '"#148"')))
            cleared, cleared_digest = listing(ok_ml.replace('  "prog_exact", "#147";\n', ""))
            exact, = [row for row in cleared if row["program"] == "prog_exact"]
            self.assertEqual(exact["expected_rejection"], "")
            self.assertNotEqual(original_digest, cleared_digest)

    def test_classify_run_and_pair_on_canned_cli_outputs(self):
        target = "val f : ∀n[0 ≤ n]. Integer n → Integer n\n"

        acc_exact = parity_tally.classify_run(
            0, "", "val f :\n  ∀n[0 ≤ n].   Integer n → Integer n\n", [], target,
        )
        self.assertEqual(acc_exact["outcome"], "accepts")
        self.assertEqual(acc_exact["checker_verdict"], "accepted")
        self.assertEqual(acc_exact["target_match"], "yes")

        acc_diff = parity_tally.classify_run(
            0, "", "val f : ∀n[1 ≤ n]. Integer n → Integer n\n", [], target,
        )
        self.assertEqual(acc_diff["outcome"], "accepts")
        self.assertEqual(acc_diff["target_match"], "no")

        acc_no_target = parity_tally.classify_run(
            0, "", "val f : Int -> Int\n", ["-no_check"], None,
        )
        self.assertEqual(acc_no_target["checker_verdict"], "")
        self.assertEqual(acc_no_target["target_match"], "no target")

        rej_search = parity_tally.classify_run(
            2,
            "No answer in num: numerical abduction failed\n"
            "Perhaps increase the -num_abduction_timeout parameter.\n",
            None, [], target,
        )
        self.assertEqual(rej_search["outcome"], "rejects")
        self.assertEqual(rej_search["rejection_kind"], "search_failure")
        self.assertEqual(rej_search["detail"], "No answer in num: numerical abduction failed")

        rej_val = parity_tally.classify_run(
            2,
            "The definition of x is not a value, so its type cannot be generalized over a\n",
            None, [], None,
        )
        self.assertEqual(rej_val["outcome"], "rejects")
        self.assertEqual(rej_val["rejection_kind"], "value_restriction")

        refuted = parity_tally.classify_run(
            2,
            'File "p.gadt", line 1, characters 0-1:\n'
            "Checker: [refuted] 1 obligation fails:\n"
            "To skip this check, use -no_check.\n",
            None, [], target,
        )
        self.assertEqual(refuted["outcome"], "checker_refuted")
        self.assertEqual(refuted["checker_verdict"], "refuted")
        self.assertTrue(refuted["detail"].startswith("Checker: [refuted]"))

        undecided = parity_tally.classify_run(
            2,
            "Checker: [undecided] solver ran out of its limit\n"
            "To skip this check, use -no_check.\n",
            None, [], target,
        )
        self.assertEqual(undecided["outcome"], "checker_undecided")
        self.assertEqual(undecided["checker_verdict"], "undecided")

        legacy_refuted = parity_tally.classify_run(
            2,
            "Checker: these conclusions cannot hold together with the others sharing their choice of types:\n",
            None, [], target,
        )
        self.assertEqual(legacy_refuted["outcome"], "checker_refuted")

        checker_other = parity_tally.classify_run(
            2, "Checker: 4 obligations fail:\n", None, [], target,
        )
        self.assertEqual(checker_other["outcome"], "checker_other")
        self.assertEqual(checker_other["checker_verdict"], "")

        for solver_err in (
            "Checker: the SMT solver `z3 -in` is not installed or not in PATH. "
            "Install z3 or choose a solver with -check_solver.\n",
            "Checker: z3 stopped responding\n",
            'Checker: z3: (error "line 1 column 1: unexpected end of file")\n',
        ):
            with self.subTest(solver_err=solver_err):
                err = parity_tally.classify_run(2, solver_err, None, [], target)
                self.assertEqual(err["outcome"], "error")
                self.assertEqual(err["checker_verdict"], "")

        timed_out = parity_tally.classify_run(None, "", None, [], target)
        self.assertEqual(timed_out["outcome"], "timeout")

        killed = parity_tally.classify_run(-9, "", None, [], target)
        self.assertEqual(killed["outcome"], "killed")
        self.assertEqual(killed["detail"], "signal 9")

        missing_sig = parity_tally.classify_run(0, "", None, [], target)
        self.assertEqual(missing_sig["outcome"], "error")

        unknown_opt = parity_tally.classify_run(
            2, "", None, [], target,
            err="invargent: unknown option '-bad_flag'.\nUsage: invargent [OPTIONS] source.gadt\n",
        )
        self.assertEqual(unknown_opt["outcome"], "error")
        self.assertIn("unknown option '-bad_flag'", unknown_opt["detail"])

        # A runtime warning printed before the option error does not hide it.
        warned_opt = parity_tally.classify_run(
            2, "", None, [], target,
            err=("sys:1: ResourceWarning: unclosed file <_io.TextIOWrapper name='x'>\n"
                 "invargent: unknown option '-bad_flag'.\n"
                 "Usage: invargent [OPTIONS] source.gadt\n"),
        )
        self.assertEqual(warned_opt["outcome"], "error")
        self.assertEqual(warned_opt["detail"], "invargent: unknown option '-bad_flag'.")

        # Option-error lookalike text in program output (stdout) is left alone.
        lookalike = parity_tally.classify_run(
            2,
            "f.gadt: unknown option '-x'.\nNo answer in num: numerical abduction failed\n",
            None, [], target,
        )
        self.assertEqual(lookalike["outcome"], "rejects")
        self.assertEqual(lookalike["rejection_kind"], "search_failure")

        # Once the compiler has written to stdout it is past option parsing, so
        # a lookalike on stderr (a solver shares it) leaves a checker verdict alone.
        solver_lookalike = parity_tally.classify_run(
            2, "Checker: [refuted] 1 obligation fails:\n", None, [], target,
            err="solver: unknown option '-x'.\n",
        )
        self.assertEqual(solver_lookalike["outcome"], "checker_refuted")

    @staticmethod
    def write_fake_compiler(scratch, *, fixed_signature=None, bare_flags=("-auto", "-prefer_guess")):
        """Write a fake `invargent` whose behaviour `mode.txt` selects.

        It logs each argv to `calls.jsonl`. It rejects retired search flags
        (`-old_search`, `-new_search`) with exit 2 as the real binary does.
        It refutes `liquid_bsearch_simpler_exact` unless `-no_check` is given,
        and then writes the target signature, or in mode `no_answer` rejects,
        or in mode `rerun_missing_gadti` exits 0 without writing it. When
        `fixed_signature` is set, accepting runs write that string instead of
        reading `<examples>/<name>.gadti.target`.

        `OPTION [VALUE] -help` answers as OCaml's `Arg` does for `bare_flags`
        and for two options that take an integer.
        """
        calls_log = os.path.join(scratch, "calls.jsonl")
        mode_file = os.path.join(scratch, "mode.txt")
        compiler = os.path.join(scratch, "fake_invargent")
        with open(compiler, "w", encoding="utf-8") as f:
            f.write(f"#!{sys.executable}\n")
            f.write(textwrap.dedent(f"""\
                    import json, os, sys
                    argv = sys.argv[1:]
                    with open({mode_file!r}, encoding="utf-8") as f:
                        mode = f.read().strip()
                    if argv == ["-build_profile"]:
                        sys.exit(2)
                    if argv == ["-help"]:
                        if mode == "dual_search_help":
                            print("Usage: fake_invargent [OPTIONS] source.gadt")
                            print("  -old_search  Use the legacy search loop")
                            sys.exit(0)
                        if mode == "new_search_only_help":
                            print("Usage: fake_invargent [OPTIONS] source.gadt")
                            print("  -new_search  Use the rewritten search loop")
                            sys.exit(0)
                        if mode == "help_fail":
                            print("broken binary", file=sys.stderr)
                            sys.exit(2)
                        print("Usage: fake_invargent [OPTIONS] source.gadt")
                        sys.exit(0)
                    if argv[-1] == "-help":
                        valued = ("-iterations_timeout", "-num_abduction_timeout")
                        if argv[0] in valued and argv[1].isdigit():
                            sys.exit(0)
                        if argv[0] in valued:
                            print(f"fake_invargent: wrong argument '{{argv[1]}}'; option "
                                  f"'{{argv[0]}}' expects an integer.", file=sys.stderr)
                            sys.exit(2)
                        if argv[0] in {bare_flags!r}:
                            sys.exit(0)
                        print(f"fake_invargent: unknown option '{{argv[0]}}'.", file=sys.stderr)
                        sys.exit(2)
                    with open({calls_log!r}, "a", encoding="utf-8") as log:
                        log.write(json.dumps(argv) + "\\n")
                    for retired in ("-old_search", "-new_search"):
                        if retired in argv:
                            print(f"fake_invargent: unknown option '{{retired}}'.", file=sys.stderr)
                            sys.exit(2)
                    gadt = argv[-1]
                    name = gadt[:-5]
                    if mode == "trace" and "-trace" in argv:
                        print("TRACE pass 1 pass_count=99 t=0.000s")
                        if name == "broader_guard":
                            print("Syntax error")
                            sys.exit(2)
                        print("TRACE pass 8 restart retry supplier pass_count=11 t=0.001s", file=sys.stderr)
                        print("TRACE pass 0 pass_count=1 t=0.000s", file=sys.stderr)
                        print("TRACE solve done pass=17 t=0.002s", file=sys.stderr)
                    if mode == "trace" and name == "capped_pair":
                        print("No answer in type: term abduction failed")
                        sys.exit(2)
                    if mode == "missing_gadti":
                        sys.exit(0)
                    if mode in ("unknown_option", "warned_unknown_option"):
                        if mode == "warned_unknown_option":
                            print("sys:1: ResourceWarning: unclosed file", file=sys.stderr)
                        print("fake_invargent: unknown option '-bad_flag'.", file=sys.stderr)
                        sys.exit(2)
                    if mode == "lookalike":
                        print("fake_invargent: unknown option '-bad_flag'.")
                        print("No answer in num: numerical abduction failed")
                        sys.exit(2)
                    if mode == "missing_solver":
                        print("Checker: the SMT solver `z3 -in` is not installed or not in PATH.")
                        sys.exit(2)
                    if name == "liquid_bsearch_simpler_exact" and "-no_check" not in argv:
                        print("Checker: [refuted] 1 obligation fails:")
                        sys.exit(2)
                    if name == "liquid_bsearch_simpler_exact" and mode == "rerun_missing_gadti":
                        sys.exit(0)
                    if name == "liquid_bsearch_simpler_exact" and mode == "no_answer":
                        print("No answer in num: numerical abduction failed")
                        sys.exit(2)
                    if name == "broader_guard" and mode == "before":
                        print("No answer in num: numerical abduction failed")
                        sys.exit(2)
                    fixed_signature = {fixed_signature!r}
                    if fixed_signature is not None:
                        sig = fixed_signature
                    else:
                        target_path = os.path.join({evaluate.EXAMPLES!r}, name + ".gadti.target")
                        with open(target_path, encoding="utf-8") as f:
                            sig = f.read()
                    with open(name + ".gadti", "w", encoding="utf-8") as out:
                        out.write(sig)
                    sys.exit(0)
                """))
        os.chmod(compiler, 0o755)
        return compiler, calls_log, mode_file

    def _run_override_tally(self, scratch, compiler, calls_log, *args):
        """Run the CLI on five fixtures; return the process and the logged argvs by fixture.

        Without overrides, `broader_guard` has no flags, `issue2` has two bare
        ones, `capped_pair` has `-iterations_timeout 24` (its manifest row has
        `-auto`), `moving_native_menu` is in `must_decide`, and `liquid_bsearch_simpler_exact` is an expected
        rejection that gets an unchecked rerun.
        """
        if os.path.exists(calls_log):
            os.remove(calls_log)
        proc = subprocess.run(
            [sys.executable, "-B", PARITY_TALLY_PY, "--no-build", "--compiler", compiler,
             "--jobs", "1", "--check-timeout", "45000", *args,
             "broader_guard", "issue2", "capped_pair", "moving_native_menu",
             "liquid_bsearch_simpler_exact"],
            cwd=ROOT, capture_output=True, text=True, timeout=60,
        )
        calls = collections.defaultdict(list)
        if os.path.exists(calls_log):
            for line in read_text(calls_log).splitlines():
                argv = json.loads(line)
                self.assertEqual(argv[:2], ["-no_verif", "-no_ml"])
                calls[argv[-1][:-len(".gadt")]].append(" ".join(argv[2:-1]))
        return proc, dict(calls)

    def test_flag_overrides_in_single_run_and_base_compiler_modes(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-parity-flags-", dir=temp_parent()
        ) as scratch:
            compiler, calls_log, mode_file = self.write_fake_compiler(scratch)
            Path(mode_file).write_text("after", encoding="utf-8")
            plain_calls = {
                "broader_guard": ["-check_timeout 45000"],
                "issue2": ["-full_annot -keep_assert_false -check_timeout 45000"],
                "capped_pair": ["-iterations_timeout 24 -check_timeout 45000"],
                "moving_native_menu": ["-check_timeout 0"],
                "liquid_bsearch_simpler_exact": [
                    "-check_timeout 45000", "-check_timeout 45000 -no_check"],
            }
            # `-full_annot` is dropped from the one row that has it, the valued
            # option is replaced, and `must_decide` keeps `-check_timeout 0`.
            overrides = [
                "--drop-flag", "-full_annot", "--drop-flag=-iterations_timeout",
                "--add-flag", "-auto", "--add-flag", "-iterations_timeout  60",
            ]
            added = "-auto -iterations_timeout 60"
            changed_flags = {
                "broader_guard": added,
                "issue2": "-keep_assert_false " + added,
                "capped_pair": added,
                "moving_native_menu": added,
                "liquid_bsearch_simpler_exact": added,
            }
            changed_calls = {
                "broader_guard": [added + " -check_timeout 45000"],
                "issue2": [f"-keep_assert_false {added} -check_timeout 45000"],
                "capped_pair": [added + " -check_timeout 45000"],
                "moving_native_menu": [added + " -check_timeout 0"],
                "liquid_bsearch_simpler_exact": [
                    added + " -check_timeout 45000", added + " -check_timeout 45000 -no_check"],
            }
            headers = ["# drop_flags: -full_annot -iterations_timeout",
                       "# add_flags: " + added]

            def header(path):
                return [line for line in read_text(path).splitlines()
                        if line.startswith("# ") and not line.startswith("# date: ")]

            single = os.path.join(scratch, "single.csv")
            plain = os.path.join(scratch, "plain.csv")
            proc, calls = self._run_override_tally(
                scratch, compiler, calls_log, "--out", plain)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertEqual(calls, plain_calls)
            proc, calls = self._run_override_tally(
                scratch, compiler, calls_log, "--out", single, *overrides)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertEqual(calls, changed_calls)
            self.assertEqual({r["program"]: r["flags"] for r in read_csv_rows(single)},
                             changed_flags)
            # The overrides are the only header lines the options add.
            self.assertEqual([line for line in header(single) if line not in headers],
                             header(plain))
            self.assertEqual([line for line in header(single) if line in headers], headers)
            diff = run_compare(plain, single)
            self.assertIn("input changed: flags ('' -> '-auto -iterations_timeout 60')",
                          diff.stdout)

            out_dir = os.path.join(scratch, "compare")
            proc, calls = self._run_override_tally(
                scratch, compiler, calls_log, "--base-compiler", compiler,
                "--out", out_dir, *overrides)
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            self.assertIn("No row differences.", proc.stdout)
            self.assertEqual(calls, {name: runs * 2 for name, runs in changed_calls.items()})
            for side in ("base.csv", "head.csv"):
                path = os.path.join(out_dir, side)
                self.assertEqual({r["program"]: r["flags"] for r in read_csv_rows(path)},
                                 changed_flags)
                self.assertEqual([line for line in header(path) if "_flags:" in line], headers)

            # A row that already has the added option and value runs as before.
            proc, calls = self._run_override_tally(
                scratch, compiler, calls_log, "--add-flag=-iterations_timeout 24")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertEqual(calls["capped_pair"], plain_calls["capped_pair"])
            self.assertEqual(calls["broader_guard"],
                             ["-iterations_timeout 24 -check_timeout 45000"])

    def test_every_compiler_option_is_classified_for_add_flag(self):
        help_text = subprocess.run([evaluate.DEV_EXE, "-help"], capture_output=True, text=True,
                                   encoding="utf-8", check=True, timeout=10).stdout
        names = set()
        for line in help_text.splitlines()[1:]:
            option = re.match(r"  (-\S+) ", line)
            self.assertIsNotNone(option, f"not an option line: {line!r}")
            names.add(option[1])
        # `--add-flag` cannot spell a name with two dashes.
        names.remove("--help")
        reserved = parity_tally.RESERVED_FLAGS.keys()
        accepted = SEARCH_AND_CHECKER_FLAGS | ANNOTATION_FLAGS
        self.assertEqual(reserved & accepted, set(), "options both reserved and accepted")
        self.assertEqual(names - reserved - accepted, set(),
                         "new options: add each to RESERVED_FLAGS or SEARCH_AND_CHECKER_FLAGS")
        self.assertEqual((reserved | accepted) - names, set(),
                         "classified options that the compiler no longer has")

    def test_flag_overrides_refuse_before_any_fixture_runs(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-parity-flags-", dir=temp_parent()
        ) as scratch:
            compiler, calls_log, mode_file = self.write_fake_compiler(scratch)
            Path(mode_file).write_text("after", encoding="utf-8")
            counts = os.path.join(scratch, "suite.tsv")
            usage = (
                (["--add-flag", "auto"], "expected an option name, got 'auto'"),
                (["--add-flag="], "expected one compiler option"),
                (["--add-flag", "-auto -prefer_guess"], "expected one compiler option"),
                (["--add-flag", "-iterations_timeout 1 2"], "expected an option name, got '2'"),
                (["--add-flag", "-iterations_timeout=5"], "expected an option name"),
                (["--add-flag", "-auto", "--add-flag", "-auto"], "-auto given twice"),
                (["--drop-flag", "-auto", "--drop-flag", "-auto"], "-auto given twice"),
                (["--drop-flag", "-auto", "--add-flag", "-auto"], "both dropped and added"),
                (["--drop-flag", "-iterations_timeout 24"], "without a value"),
                (["--add-flag", "-check_timeout 5"], "reserved: use --check-timeout"),
                (["--add-flag", "-trace"], "reserved: use --cli-pass-counts"),
                (["--add-flag", "-reducer_counts"], "reserved: use --reducer-counts"),
                (["--add-flag", "-no_check"], "reserved: the tally sets it"),
                (["--add-flag", "-check_log log"], "reserved: it changes"),
                (["--add-flag", "-horn_check_answer"], "reserved: it changes"),
                (["--add-flag", "-check_solver cvc5"], "reserved: the tally runs z3"),
                (["--add-flag", "-show_extypes"], "reserved: it changes"),
                (["--add-flag", "--no-build"], "expected one argument"),
                (["--add-flag", "-auto", "--suite-pass-counts", counts],
                 "cannot be combined with suite pass counts"),
            )
            compiler_or_rows = (
                (["--add-flag", "-bogus"], "does not accept -bogus without a value"),
                (["--add-flag", "-bogus 3"], "does not accept -bogus 3"),
                (["--add-flag", "-iterations_timeout"],
                 "does not accept -iterations_timeout without a value"),
                (["--add-flag", "-iterations_timeout x"], "wrong argument 'x'"),
                (["--add-flag", "-auto 5"], "-auto takes no value"),
                (["--drop-flag", "-prefer_guess"], "no selected fixture has -prefer_guess"),
                (["--add-flag", "-iterations_timeout 60"],
                 "-iterations_timeout has another value in capped_pair (24); "
                 "add --drop-flag=-iterations_timeout to replace it"),
            )
            out = os.path.join(scratch, "out")
            for status, cases in ((2, usage), (1, compiler_or_rows)):
                for args, message in cases:
                    for mode in ([], ["--base-compiler", compiler]):
                        with self.subTest(args=args, mode=mode):
                            proc, calls = self._run_override_tally(
                                scratch, compiler, calls_log, *mode, "--out", out, *args)
                            self.assertEqual(proc.returncode, status, proc.stdout + proc.stderr)
                            self.assertIn(message, proc.stderr)
                            self.assertEqual(calls, {})
                            self.assertFalse(os.path.exists(out))

            # The output path names the solver: the refusal leaves its bytes alone.
            solver = Path(scratch, "base.csv")
            solver.write_text("solver", encoding="utf-8")
            for args in (["--out", str(solver)],
                         ["--base-compiler", compiler, "--out", scratch]):
                with self.subTest(args=args):
                    proc, calls = self._run_override_tally(
                        scratch, compiler, calls_log, *args,
                        "--add-flag", f"-check_solver {solver}")
                    self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
                    self.assertEqual(calls, {})
                    self.assertEqual(solver.read_text(encoding="utf-8"), "solver")

            # The head accepts this option, so only the baseline's own probe refuses it.
            base_dir = os.path.join(scratch, "base")
            os.mkdir(base_dir)
            base, base_log, base_mode = self.write_fake_compiler(base_dir, bare_flags=())
            Path(base_mode).write_text("after", encoding="utf-8")
            proc, calls = self._run_override_tally(
                scratch, compiler, calls_log, "--base-compiler", base, "--add-flag", "-auto")
            self.assertEqual(proc.returncode, 1, proc.stdout + proc.stderr)
            self.assertIn(f"{base} does not accept -auto", proc.stderr)
            self.assertEqual(calls, {})
            self.assertFalse(os.path.exists(base_log))

    def test_flag_overrides_on_unequal_selections(self):
        def fixture(program, flags):
            return {"program": program, "flags": flags, "must_decide": "1"}

        base = [fixture("a", "-full_annot -affine_penalty -1"), fixture("b", "")]
        head = [fixture("a", "")]
        overrides = parity_tally.parse_flag_overrides([], ["-affine_penalty"])
        # One side having the option is enough, and the inputs stay as they were.
        new_base, new_head = parity_tally.apply_flag_overrides(overrides, base, head)
        self.assertEqual(new_base, [fixture("a", "-full_annot"), fixture("b", "")])
        self.assertEqual(new_head, head)
        self.assertEqual(base[0]["flags"], "-full_annot -affine_penalty -1")
        for flags in ("stray", "-x 1 2", "-x -x"):
            with self.subTest(flags=flags), self.assertRaisesRegex(ValueError, "^odd: "):
                parity_tally.apply_flag_overrides(overrides, base, [fixture("odd", flags)])

    def test_added_flag_probe_reads_the_built_compiler(self):
        for add in ("-auto", "-iterations_timeout 24", "-affine_penalty -1", "-disable cycles"):
            with self.subTest(accepted=add):
                parity_tally.check_added_flags(
                    evaluate.DEV_EXE, parity_tally.parse_flag_overrides([add], []))
        for add in ("-bogus", "-auto 5", "-iterations_timeout", "-iterations_timeout x",
                    "-disable", "-disable bogus"):
            with self.subTest(refused=add), self.assertRaisesRegex(RuntimeError, "^--add-flag: "):
                parity_tally.check_added_flags(
                    evaluate.DEV_EXE, parity_tally.parse_flag_overrides([add], []))

    def test_cli_pass_counts_evidence(self):
        refusal = ("The right-hand side of let rec x is not a value: "
                   "a function, a constructor applied to values, or another variable\n")
        trace = "TRACE pass 0 pass_count=1 t=0.000s\n"
        for status, out, err, expected in (
            (2, refusal, "", ("", "refused_before_search")),
            (2, refusal, trace, (1, "cli")),
            (2, "No answer in type: term abduction failed", "", ("", "unavailable")),
            (2, refusal, trace + "TRACE pass 1 t=0.001s\n", ("", "unavailable")),
            (None, "", trace, ("", "unavailable")),
            (-9, "", trace, ("", "unavailable")),
            (2, "Checker: solver crashed", trace, ("", "unavailable")),
        ):
            with self.subTest(status=status, out=out, err=err):
                result = parity_tally.classify_run(status, out, None, [], None)
                self.assertEqual(parity_tally.traced_pass_count(err, result), expected)

    def test_reducer_counts(self):
        report = "Pending-row reducer: regions=3 infeasible_stops=1 work=40 out_of_fuel=0\n"
        blank = ("",) * 4
        for status, err, counts, detail in (
            (2, "Syntax error\n" + report, ("3", "1", "40", "0"), "Syntax error"),
            (2, "Syntax error\n", blank, "Syntax error"),
            (2, "Syntax error\n" + report[:-3] + "\n", blank, None),
            (None, "", blank, ""),
        ):
            with self.subTest(status=status, err=err), mock.patch.object(
                    evaluate, "run_split", return_value=(status, "", err, 0.0)):
                result = parity_tally.run_single(
                    "compiler", "p", b"", ["-reducer_counts"], 0, 1, (), None)
                self.assertEqual(result["reducer_counts"], counts)
                if detail is not None:
                    self.assertEqual(result["detail"], detail)

    def test_reducer_counts_from_the_compiler(self):
        command = [evaluate.DEV_EXE, "-no_check", "-no_ml", "-no_verif"]
        with tempfile.TemporaryDirectory(dir=temp_parent()) as scratch:
            shutil.copy(os.path.join(evaluate.EXAMPLES, "binomial_heap_merge.gadt"), scratch)
            for flags, lines in (([], 0), (["-reducer_counts"], 1)):
                proc = subprocess.run(command + flags + ["binomial_heap_merge.gadt"], cwd=scratch,
                                      capture_output=True, text=True, timeout=120)
                self.assertEqual(proc.returncode, 0, proc.stderr)
                self.assertNotIn("Pending-row reducer", proc.stdout)
                self.assertEqual(proc.stderr.count("Pending-row reducer"), lines)
            out = os.path.join(scratch, "tally")
            proc = subprocess.run(
                [sys.executable, "-B", PARITY_TALLY_PY, "--no-build", "--jobs", "1",
                 "--base-compiler", evaluate.DEV_EXE, "--reducer-counts", "--out", out,
                 "binomial_heap_merge", "binary_plus"],
                cwd=ROOT, capture_output=True, text=True, timeout=240)
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            for side in ("base.csv", "head.csv"):
                heap, plus = read_csv_rows(os.path.join(out, side))
                self.assertIn("-reducer_counts", heap["flags"].split())
                # Four different values, so that a swapped pair shows.
                self.assertEqual([heap[c] for c in parity_tally.REDUCER_COLUMNS],
                                 ["42", "1", "12828", "0"])
                self.assertEqual([plus[c] for c in parity_tally.REDUCER_COLUMNS], ["0"] * 4)
            header, _, _ = evaluate.read_csv_with_header(os.path.join(out, "head.csv"))
            self.assertEqual(evaluate.parse_header_meta(header)["invargent"], unbuilt_revision())

    @staticmethod
    def suite_header(compiler, timeout=60000, revision=None):
        rev = revision or parity_tally.resolve_git_commit("HEAD")
        return (f"# suite-v1\tinvargent={rev}\tcompiler_sha256={evaluate.file_sha256(compiler)}"
                f"\ttests_sha256={'a' * 64}\tcheck_timeout_ms={timeout}\tslice=all\targv=[]\n")

    def test_suite_provenance_writer(self):
        with suite_checkout() as write, tempfile.TemporaryDirectory(dir=temp_parent()) as scratch:
            counts = Path(scratch, "counts.tsv")
            tests = Path(CHECK_FLAGS_EXE).with_name("Tests.exe")
            env = dict(os.environ, INVARGENT_PASS_COUNTS=str(counts),
                       INVARGENT_CHECK_TIMEOUT_MS="60000", OUNIT_SHARDS="2")
            env.pop("INVARGENT_TEST_SLICE", None)
            args = [str(tests), "-only-name", "InvarGenT:broader_guard:"]
            proc = subprocess.run(args, cwd=ROOT, env=env, capture_output=True, timeout=90)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            header = counts.read_text(encoding="utf-8").splitlines()[0]
            self.assertIn("tests_sha256=" + evaluate.file_sha256(tests), header)
            self.assertEqual(json.loads(header.split("argv=")[1]), args)
            loaded = parity_tally.load_suite_pass_counts([counts], evaluate.DEV_EXE, 60000)
            self.assertIn(("new", "broader_guard"), loaded)
            saved = counts.read_bytes()
            proc = subprocess.run(args, cwd=ROOT, env=env, capture_output=True, timeout=90)
            self.assertEqual(proc.returncode, 2, proc.stderr)
            self.assertIn(b"Cannot initialize INVARGENT_PASS_COUNTS", proc.stderr)
            self.assertEqual(counts.read_bytes(), saved)

            stale = Path(scratch, "Tests.exe")
            shutil.copy(tests, stale)
            Path(scratch, "Main.exe").write_bytes(b"different CLI")
            env["INVARGENT_PASS_COUNTS"] = str(Path(scratch, "stale.tsv"))
            proc = subprocess.run([str(stale), *args[1:]], cwd=ROOT, env=env,
                                  capture_output=True, timeout=90)
            self.assertEqual(proc.returncode, 2, proc.stderr)
            self.assertIn(b"Main.exe differs from the suite build", proc.stderr)
            self.assertFalse(Path(env["INVARGENT_PASS_COUNTS"]).exists())

            subprocess.run(["git", "config", "--local", "status.showUntrackedFiles", "no"],
                           check=True, cwd=evaluate.ROOT)
            write("examples/changed.gadt", "let changed = 1")
            with self.assertRaisesRegex(ValueError, "require clean"):
                parity_tally.load_suite_pass_counts([counts], evaluate.DEV_EXE, 60000)

    def test_suite_revision_in_a_dune_sandbox(self):
        with _temp_git_repo({"src/Main.ml": "(* built *)"}) as (repo, head, *_), \
                tempfile.TemporaryDirectory(dir=temp_parent()) as build, \
                mock.patch.dict(os.environ, DUNE_SOURCEROOT=repo):
            tree = Path(build, ".sandbox", "hash", "default")
            tree.mkdir(parents=True)
            with mock.patch.object(evaluate, "ROOT", str(tree)):
                # A copy of the sources without a repository is not a sandbox.
                with self.assertRaises(subprocess.CalledProcessError):
                    parity_tally.suite_revision()
                Path(build, ".sandbox", ".git").touch()
                self.assertEqual(parity_tally.suite_revision(), head)

    def test_suite_provenance_refuses_mismatches_before_tally(self):
        with suite_checkout(), tempfile.TemporaryDirectory(dir=temp_parent()) as scratch:
            compiler, log, mode = self.write_fake_compiler(scratch)
            Path(mode).write_text("before", encoding="utf-8")
            counts = Path(scratch, "counts.tsv")
            row = "new\tbroader_guard\tcase\t11\t8\n"
            good = Path(scratch, "good.tsv")
            good.write_text(self.suite_header(compiler) + row, encoding="utf-8")
            for option, header, reason in (
                ("--suite-pass-counts", "", "missing or invalid suite-v1 provenance"),
                ("--suite-pass-counts", self.suite_header(compiler, revision="0" * 40),
                 "suite revision mismatch"),
                ("--base-suite-pass-counts", self.suite_header(mode), "suite compiler_sha256 mismatch"),
                ("--suite-pass-counts", self.suite_header(compiler, 10000), "suite check_timeout_ms mismatch"),
            ):
                with self.subTest(reason=reason):
                    counts.write_text(header + row, encoding="utf-8")
                    proc = subprocess.run([
                        sys.executable, "-B", PARITY_TALLY_PY, "--no-build", "--jobs", "1",
                        "--compiler", compiler, "--base-compiler", compiler, "--cli-pass-counts",
                        "--suite-pass-counts", str(good), option, str(counts),
                        "--out", scratch, "broader_guard",
                    ], cwd=ROOT, capture_output=True, text=True, timeout=30)
                    self.assertEqual(proc.returncode, 1, proc.stdout + proc.stderr)
                    self.assertIn(reason, proc.stderr)
                    self.assertIn(str(counts), proc.stderr)
                    self.assertFalse(Path(log).exists())
                    self.assertFalse(Path(scratch, "base.csv").exists())

    def test_cli_pass_counts_per_side(self):
        with suite_checkout(), tempfile.TemporaryDirectory(dir=temp_parent()) as scratch:
            compiler, log, mode = self.write_fake_compiler(scratch, fixed_signature="val x : Int\n")
            Path(mode).write_text("trace", encoding="utf-8")
            base = Path(scratch, "base.tsv")
            head = Path(scratch, "head.tsv")
            header = self.suite_header(compiler, 45000)
            base.write_text(header + "new\tmoving_interval_guard\tbase case\t11\t0\n", encoding="utf-8")
            head.write_text(header + "new\tcapped_pair\thead case\t24\t12\n"
                            "new\tbench/floor/broader_guard\tfloor\t11\t9\n"
                            "old\tmoving_interval_guard\told\t11\t5\n", encoding="utf-8")
            args = [sys.executable, "-B", PARITY_TALLY_PY, "--no-build", "--jobs", "1",
                    "--compiler", compiler, "--check-timeout", "45000", "--cli-pass-counts",
                    "--suite-pass-counts", str(head)]
            names = ["moving_interval_guard", "capped_pair", "broader_guard",
                     "liquid_bsearch_simpler_exact"]
            single = os.path.join(scratch, "single.csv")
            proc = subprocess.run(args + ["--out", single] + names, cwd=ROOT,
                                  capture_output=True, text=True, timeout=30)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertIn("suite=1, cli=2, refused_before_search=1, unavailable=0", proc.stdout)
            compare = args + ["--base-compiler", compiler, "--base-suite-pass-counts", str(base),
                              "--out", scratch]
            proc = subprocess.run(compare + names, cwd=ROOT, capture_output=True,
                                  text=True, timeout=30)
            self.assertEqual(proc.returncode, 1, proc.stdout + proc.stderr)
            self.assertIn("field changed: new_pass_count_source", proc.stdout)
            self.assertNotIn("field changed: new_detail", proc.stdout)
            calls = [json.loads(line) for line in read_text(log).splitlines()]
            self.assertEqual(len(calls), 15)  # Four checked runs and one unchecked per tally.
            for index, side in enumerate(("single", "base", "head")):
                rows = read_csv_rows(os.path.join(scratch, side + ".csv"))
                self.assertEqual([r["program"] for r in rows], names)
                expected = ([("0", "suite"), ("11", "cli")] if side == "base"
                            else [("11", "cli"), ("12", "suite")])
                expected += [("", "refused_before_search"), ("11", "cli")]
                self.assertEqual([(r["new_max_pass_count"], r["new_pass_count_source"])
                                  for r in rows], expected)
                # Only the base traces this rejection. Its last stderr line is a solve event.
                self.assertEqual(rows[1]["new_detail"], "No answer in type: term abduction failed")
                self.assertEqual(rows[2]["new_detail"], "Syntax error")
                self.assertEqual(rows[3]["new_outcome"], "checker_refuted")
                batch = calls[index * 5:index * 5 + 5]
                for row, argv, (_, source) in zip(rows, batch, expected):
                    self.assertEqual("-trace" in argv, source != "suite")
                    self.assertEqual(argv[argv.index("-check_timeout") + 1],
                                     "0" if row["must_decide"] == "1" else "45000")
                    if source != "suite":
                        self.assertEqual(row["new_suite_max_pass_count"], "")
                        self.assertEqual(row["new_suite_max_pass_budget"], "")
                self.assertEqual(batch[1][2:4], ["-iterations_timeout", "24"])
                self.assertIn("-no_check", batch[-1])
                self.assertNotIn("-trace", batch[-1])

            for option, filename in (("--base-suite-pass-counts", "head.csv"),
                                     ("--suite-pass-counts", "base.csv")):
                path = Path(scratch, filename)
                path.write_bytes(head.read_bytes())
                proc = subprocess.run(compare + [option, str(path)] + names, cwd=ROOT,
                                      capture_output=True, text=True, timeout=30)
                self.assertEqual(proc.returncode, 1, proc.stdout + proc.stderr)
                self.assertIn("aliases", proc.stderr)
                self.assertEqual(path.read_bytes(), head.read_bytes())

    def test_cli_with_fake_compiler_and_compare_diff(self):
        with suite_checkout(), tempfile.TemporaryDirectory(
            prefix="invargent-parity-cli-", dir=temp_parent()
        ) as scratch:
            compiler, calls_log, mode_file = self.write_fake_compiler(scratch)

            csv_before = os.path.join(scratch, "before.csv")
            csv_after = os.path.join(scratch, "after.csv")
            suite_counts = os.path.join(scratch, "suite.tsv")
            with open(suite_counts, "w", encoding="utf-8") as f:
                f.write(self.suite_header(compiler, 45000))
                # Archived old records stay ignored; the new search's maximum
                # comes from its budget-24 case, past the budget-11 case's count,
                # and equal-count ties pick the smaller budget.
                f.write("old\tbroader_guard\tbroader_guard\t11\t8\n")
                f.write("new\tbroader_guard\tbroader_guard\t11\t9\n")
                f.write("new\tbroader_guard\tbroader_guard: wide\t24\t22\n")
                f.write("new\tliquid_bsearch_simpler_exact\tliquid_bsearch_simpler_exact\t11\t12\n")
                f.write("new\tbench/floor/fft.tested\t#329: floor fft\t11\t3\n")
            selected = [
                "broader_guard",
                "moving_interval_guard",
                "liquid_bsearch_simpler_exact",
            ]

            with open(mode_file, "w", encoding="utf-8") as f:
                f.write("before")
            rel_compiler = os.path.relpath(compiler, ROOT)
            proc1 = subprocess.run(
                [
                    sys.executable, "-B", PARITY_TALLY_PY,
                    "--no-build", "--compiler", rel_compiler, "--jobs", "1",
                    "--check-timeout", "45000", "--out", csv_before,
                    "--suite-pass-counts", suite_counts,
                    *selected,
                ],
                cwd=ROOT, capture_output=True, text=True, timeout=30,
            )
            self.assertEqual(proc1.returncode, 0, proc1.stderr)
            self.assertIn("Corpus tally (3 fixtures; ", proc1.stdout)
            self.assertIn("  accepts: 1", proc1.stdout)
            self.assertIn("  rejects: 1", proc1.stdout)
            self.assertIn("  checker_refuted: 1", proc1.stdout)
            rows = {row["program"]: row for row in read_csv_rows(csv_before)}
            guard = rows["broader_guard"]
            for row in rows.values():
                for column in parity_tally.CSV_COLUMNS:
                    if column.startswith("old_"):
                        self.assertEqual(row[column], "", (row["program"], column))
                self.assertNotEqual(row["new_outcome"], "")
            self.assertEqual(guard["new_suite_max_pass_count"], "22")
            self.assertNotIn("new_pass_count_source", guard)
            self.assertEqual(guard["new_suite_max_pass_case"], "broader_guard: wide")
            self.assertEqual(guard["new_suite_max_pass_budget"], "24")
            self.assertEqual(guard["new_suite_pass_headroom"], "2")
            self.assertEqual(
                rows["liquid_bsearch_simpler_exact"]["new_suite_pass_headroom"], "-1")
            for column in ("max_pass_count", "max_pass_case", "max_pass_budget",
                           "pass_headroom"):
                self.assertEqual(rows["moving_interval_guard"][f"new_suite_{column}"], "")

            # A record written before the case and budget were recorded.
            legacy = os.path.join(scratch, "legacy.tsv")
            with open(legacy, "w", encoding="utf-8") as f:
                f.write("new\tbroader_guard\t11\n")
            with self.assertRaisesRegex(ValueError, "lacks its case and budget"):
                parity_tally.load_suite_pass_counts([legacy], compiler, 45000)
            with open(suite_counts, "a", encoding="utf-8") as f:
                f.write("new\tbroader_guard\tbroader_guard\t11\t-1\n")
            with self.assertRaisesRegex(ValueError, "malformed fixture pass count"):
                parity_tally.load_suite_pass_counts([suite_counts], compiler, 45000)
            with open(suite_counts, "w", encoding="utf-8") as f:
                f.write(self.suite_header(compiler, 45000))
                f.write("new\tbroader_guard\t\t11\t3\n")
            with self.assertRaisesRegex(ValueError, "malformed fixture pass count"):
                parity_tally.load_suite_pass_counts([suite_counts], compiler, 45000)

            # Verify must_decide received -check_timeout 0 while others got 45000,
            # and no retired search flag is passed.
            recorded = [
                json.loads(line)
                for line in read_text(calls_log).splitlines()
                if line.strip()
            ]
            # The refuted expected rejection reruns once with -no_check.
            variants = []
            for argv in recorded:
                self.assertNotIn("-old_search", argv)
                self.assertNotIn("-new_search", argv)
                prog = argv[-1][:-5]
                idx = argv.index("-check_timeout")
                expected_ct = "0" if prog == "moving_interval_guard" else "45000"
                self.assertEqual(argv[idx + 1], expected_ct, argv)
                variants.append((prog, argv[idx + 2:-1]))
            self.assertEqual(variants, [
                ("broader_guard", []),
                ("moving_interval_guard", []),
                ("liquid_bsearch_simpler_exact", []),
                ("liquid_bsearch_simpler_exact", ["-no_check"]),
            ])
            refuted = rows["liquid_bsearch_simpler_exact"]
            self.assertEqual(refuted["outcome"], "checker_refuted")
            self.assertEqual(refuted["new_target_match"], "yes")
            self.assertEqual(refuted["new_signature_sha256"], "")
            self.assertIn("Unchecked target matches (among refuted expected rejections):\n"
                          "  new: yes=1 (1 refuted)", proc1.stdout)
            self.assertIn("# search: new", read_text(csv_before))

            with open(mode_file, "w", encoding="utf-8") as f:
                f.write("after")
            proc2 = subprocess.run(
                [
                    sys.executable, "-B", PARITY_TALLY_PY,
                    "--no-build", "--compiler", compiler, "--jobs", "1",
                    "--check-timeout", "45000", "--out", csv_after,
                    *selected,
                ],
                cwd=ROOT, capture_output=True, text=True, timeout=30,
            )
            self.assertEqual(proc2.returncode, 0, proc2.stderr)
            self.assertIn("  accepts: 2", proc2.stdout)

            # compare.py pairs the two tally CSVs cleanly by program.
            diff = run_compare(csv_before, csv_after)
            self.assertEqual(diff.returncode, 0, diff.stderr)
            self.assertIn("Paired rows: 3. Unpaired rows: 0.", diff.stdout)
            self.assertIn("verdict changed: outcome ('rejects' -> 'accepts')", diff.stdout)
            self.assertNotIn("input unknown:", diff.stdout)

            # Negative control: retired --search CLI option is rejected by argparse.
            for mode in ("old", "new", "both"):
                with self.subTest(retired_search=mode):
                    bad_search = subprocess.run(
                        [
                            sys.executable, "-B", PARITY_TALLY_PY,
                            "--no-build", "--search", mode, "broader_guard",
                        ],
                        cwd=ROOT, capture_output=True, text=True, timeout=30,
                    )
                    self.assertEqual(bad_search.returncode, 2)
                    self.assertIn("unrecognized arguments: --search", bad_search.stderr)

            # Negative control: exit 0 without writing .gadti is a tool error.
            with open(mode_file, "w", encoding="utf-8") as f:
                f.write("missing_gadti")
            bad = subprocess.run(
                [
                    sys.executable, "-B", PARITY_TALLY_PY,
                    "--no-build", "--compiler", compiler, "--jobs", "1",
                    "broader_guard",
                ],
                cwd=ROOT, capture_output=True, text=True, timeout=30,
            )
            self.assertNotEqual(bad.returncode, 0)
            self.assertIn("tool error on fixture(s): broader_guard", bad.stderr)

            # Negative control: compiler rejecting an unknown option is a tool error,
            # not a search regression, also when a runtime warning precedes it on stderr.
            for mode in ("unknown_option", "warned_unknown_option"):
                with self.subTest(mode=mode):
                    with open(mode_file, "w", encoding="utf-8") as f:
                        f.write(mode)
                    bad_opt = subprocess.run(
                        [
                            sys.executable, "-B", PARITY_TALLY_PY,
                            "--no-build", "--compiler", compiler, "--jobs", "1",
                            "broader_guard",
                        ],
                        cwd=ROOT, capture_output=True, text=True, timeout=30,
                    )
                    self.assertNotEqual(bad_opt.returncode, 0)
                    self.assertIn("tool error on fixture(s): broader_guard", bad_opt.stderr)

            # Option-error lookalike text in program output stays a rejection.
            with open(mode_file, "w", encoding="utf-8") as f:
                f.write("lookalike")
            lookalike = subprocess.run(
                [
                    sys.executable, "-B", PARITY_TALLY_PY,
                    "--no-build", "--compiler", compiler, "--jobs", "1",
                    "broader_guard",
                ],
                cwd=ROOT, capture_output=True, text=True, timeout=30,
            )
            self.assertEqual(lookalike.returncode, 0, lookalike.stderr)
            self.assertIn("  rejects: 1", lookalike.stdout)

            # Negative control: a prebuilt compiler (via --compiler or --no-build)
            # whose -help advertises -old_search or -new_search (e.g. 0fbaf58c)
            # or fails -help is refused before running any fixture.
            for mode, expected_err in (
                ("dual_search_help", "exposes retired -old_search"),
                ("new_search_only_help", "exposes retired -new_search"),
                ("help_fail", "failed -help"),
            ):
                with self.subTest(prebuilt_help_mode=mode, path="--compiler"):
                    with open(mode_file, "w", encoding="utf-8") as f:
                        f.write(mode)
                    if os.path.exists(calls_log):
                        os.remove(calls_log)
                    bad_ext = subprocess.run(
                        [
                            sys.executable, "-B", PARITY_TALLY_PY,
                            "--no-build", "--compiler", compiler, "--jobs", "1",
                            "broader_guard",
                        ],
                        cwd=ROOT, capture_output=True, text=True, timeout=30,
                    )
                    self.assertNotEqual(bad_ext.returncode, 0)
                    self.assertIn(expected_err, bad_ext.stderr)
                    self.assertFalse(os.path.exists(calls_log))
                with self.subTest(prebuilt_help_mode=mode, path="--no-build"):
                    with open(mode_file, "w", encoding="utf-8") as f:
                        f.write(mode)
                    if os.path.exists(calls_log):
                        os.remove(calls_log)
                    err_buf = io.StringIO()
                    with mock.patch.object(evaluate, "DEV_EXE", compiler), \
                         contextlib.redirect_stdout(io.StringIO()), \
                         contextlib.redirect_stderr(err_buf):
                        rc = parity_tally.main(["--no-build", "--jobs", "1", "broader_guard"])
                    self.assertNotEqual(rc, 0)
                    self.assertIn(expected_err, err_buf.getvalue())
                    self.assertFalse(os.path.exists(calls_log))

            # Negative control: missing SMT solver is a tool error.
            with open(mode_file, "w", encoding="utf-8") as f:
                f.write("missing_solver")
            bad_solver = subprocess.run(
                [
                    sys.executable, "-B", PARITY_TALLY_PY,
                    "--no-build", "--compiler", compiler, "--jobs", "1",
                    "broader_guard",
                ],
                cwd=ROOT, capture_output=True, text=True, timeout=30,
            )
            self.assertNotEqual(bad_solver.returncode, 0)
            self.assertIn("tool error on fixture(s): broader_guard", bad_solver.stderr)

    def test_cli_unchecked_reruns_and_compare_against_archived_modes(self):
        with suite_checkout(), tempfile.TemporaryDirectory(
            prefix="invargent-parity-one-", dir=temp_parent()
        ) as scratch:
            compiler, calls_log, mode_file = self.write_fake_compiler(scratch)
            suite_counts = os.path.join(scratch, "suite.tsv")
            with open(suite_counts, "w", encoding="utf-8") as f:
                f.write(self.suite_header(compiler))
                f.write("old\tbroader_guard\tbroader_guard\t11\t8\n")
                f.write("new\tbroader_guard\tbroader_guard\t11\t9\n")
            selected = ["broader_guard", "moving_interval_guard", "liquid_bsearch_simpler_exact"]

            def tally(mode):
                with open(mode_file, "w", encoding="utf-8") as f:
                    f.write(mode)
                if os.path.exists(calls_log):
                    os.remove(calls_log)
                out = os.path.join(scratch, f"new-{mode}.csv")
                proc = subprocess.run(
                    [
                        sys.executable, "-B", PARITY_TALLY_PY,
                        "--no-build", "--compiler", compiler, "--jobs", "1",
                        "--out", out, "--suite-pass-counts", suite_counts, *selected,
                    ],
                    cwd=ROOT, capture_output=True, text=True, timeout=30,
                )
                calls = [json.loads(line) for line in read_text(calls_log).splitlines()]
                rows = ({row["program"]: row for row in read_csv_rows(out)}
                        if os.path.exists(out) else {})
                return proc, calls, rows, out

            proc, calls, rows, out_new = tally("before")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertEqual(len(calls), 4)
            for argv in calls:
                self.assertNotIn("-old_search", argv)
                self.assertNotIn("-new_search", argv)
            self.assertEqual(calls[-1][-2], "-no_check")
            self.assertIn("# search: new", read_text(out_new))
            self.assertEqual(
                {name: row["outcome"] for name, row in rows.items()},
                {"broader_guard": "rejects", "moving_interval_guard": "accepts",
                 "liquid_bsearch_simpler_exact": "checker_refuted"},
            )
            self.assertIn("  new: 1 yes, 0 no, 0 no target (1 accepted)", proc.stdout)
            self.assertIn("  new: yes=1 (1 refuted)", proc.stdout)
            self.assertEqual(rows["liquid_bsearch_simpler_exact"]["new_target_match"], "yes")
            self.assertEqual(rows["broader_guard"]["new_suite_max_pass_count"], "9")

            # An unchecked run that accepts carries no checker verdict.
            name = "liquid_bsearch_simpler_exact"
            with open(os.path.join(evaluate.EXAMPLES, name + ".gadt"), "rb") as f:
                raw_bytes = f.read()
            target_text = read_text(os.path.join(evaluate.EXAMPLES, name + ".gadti.target"))
            unchecked = parity_tally.run_single(
                compiler, name, raw_bytes, [], 45000, 30, ["-no_check"],
                target_text,
            )
            self.assertEqual(unchecked["outcome"], "accepts")
            self.assertEqual(unchecked["checker_verdict"], "")
            self.assertEqual(unchecked["target_match"], "yes")

            # A -no_check rerun that does not accept is recorded, not matched.
            proc, calls, rows, out = tally("no_answer")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertEqual(rows["liquid_bsearch_simpler_exact"]["new_target_match"],
                             "no answer: rejects")

            # A -no_check rerun that raises a tool error fails the tally, and the
            # checked verdict stands beside the rerun's diagnosis.
            proc, calls, rows, out = tally("rerun_missing_gadti")
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("tool error on fixture(s): liquid_bsearch_simpler_exact", proc.stderr)
            self.assertNotIn("broader_guard", proc.stderr)
            refuted = rows["liquid_bsearch_simpler_exact"]
            self.assertEqual(refuted["outcome"], "tool_error")
            self.assertEqual(refuted["new_outcome"], "checker_refuted")
            self.assertEqual(refuted["new_target_match"], "no answer: error")
            self.assertIn("-no_check rerun: exit 0 without .gadti output", refuted["new_detail"])

            # compare.py still pairs a post-deletion `# search: new` CSV against
            # archived `# search: old` and `# search: both` parity CSVs.
            header_lines = [
                line[2:] for line in read_text(out_new).splitlines()
                if line.startswith("# ") and not line.startswith("# search:")
            ]
            out_old = os.path.join(scratch, "archived-old.csv")
            old_rows = []
            for r in read_csv_rows(out_new):
                copied = dict(r)
                for col in parity_tally.CSV_COLUMNS:
                    if col.startswith("new_"):
                        copied["old_" + col[4:]] = r[col]
                        copied[col] = ""
                old_rows.append(copied)
            parity_tally.write_csv(out_old, old_rows, header_lines + ["search: old"])

            mixed = run_compare(out_new, out_old)
            self.assertEqual(mixed.returncode, 0, mixed.stderr)
            self.assertEqual(mixed.stdout.count("Search mode changed: 'new' -> 'old'"), 1)
            self.assertIn("Paired rows: 3. Unpaired rows: 0.", mixed.stdout)
            self.assertIn("Pairs with input warnings or non-timing differences: 0.", mixed.stdout)
            self.assertNotIn("No row differences.", mixed.stdout)

            out_both = os.path.join(scratch, "archived-both.csv")
            both_rows = []
            for r in read_csv_rows(out_new):
                copied = dict(r)
                copied["outcome"] = (
                    "same_type" if r["new_outcome"] == "accepts"
                    else "new_rejects" if r["new_outcome"] == "rejects"
                    else "both_checker_refuted"
                )
                for col in parity_tally.CSV_COLUMNS:
                    if col.startswith("new_"):
                        copied["old_" + col[4:]] = r[col]
                both_rows.append(copied)
            parity_tally.write_csv(out_both, both_rows, header_lines + ["search: both"])

            mixed_both = run_compare(out_both, out_new)
            self.assertEqual(mixed_both.returncode, 0, mixed_both.stderr)
            self.assertEqual(
                mixed_both.stdout.count(
                    "Search mode changed: 'both' -> 'new' (comparing common search: new)"
                ),
                1,
            )
            self.assertIn("Paired rows: 3. Unpaired rows: 0.", mixed_both.stdout)
            self.assertIn("Pairs with input warnings or non-timing differences: 0.", mixed_both.stdout)
            self.assertNotIn("No row differences.", mixed_both.stdout)

            proc, _, _, out_new_after = tally("after")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            mixed_verdict = run_compare(out_both, out_new_after)
            self.assertEqual(mixed_verdict.returncode, 0, mixed_verdict.stderr)
            self.assertEqual(
                mixed_verdict.stdout.count(
                    "Search mode changed: 'both' -> 'new' (comparing common search: new)"
                ),
                1,
            )
            self.assertIn("verdict changed: new_outcome ('rejects' -> 'accepts')", mixed_verdict.stdout)
            self.assertIn("Pairs with input warnings or non-timing differences: 1.", mixed_verdict.stdout)

    def test_run_fixture_pair_tracks_evaluate_examples(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-parity-compiler-", dir=temp_parent()
        ) as scratch, tempfile.TemporaryDirectory(
            prefix="invargent-parity-examples-", dir=temp_parent()
        ) as custom_examples, tempfile.TemporaryDirectory(
            prefix="invargent-parity-explicit-", dir=temp_parent()
        ) as explicit_examples:
            emitted_sig = "val demo : Int\n"
            different_sig = "val demo : Bool\n"
            compiler, _calls_log, mode_file = self.write_fake_compiler(
                scratch, fixed_signature=emitted_sig
            )
            with open(mode_file, "w", encoding="utf-8") as f:
                f.write("after")

            custom_gadt = b"let only_custom = 1\n"
            with open(os.path.join(custom_examples, "only_custom_parity.gadt"), "wb") as f:
                f.write(custom_gadt)
            with open(
                os.path.join(custom_examples, "only_custom_parity.gadti.target"),
                "w",
                encoding="utf-8",
            ) as f:
                f.write(emitted_sig)

            mismatch_gadt = b"let only_custom_mismatch = 2\n"
            with open(os.path.join(custom_examples, "only_custom_mismatch.gadt"), "wb") as f:
                f.write(mismatch_gadt)
            with open(
                os.path.join(custom_examples, "only_custom_mismatch.gadti.target"),
                "w",
                encoding="utf-8",
            ) as f:
                f.write(different_sig)

            # Also shadow a fixture that exists in live examples/ so reading the
            # unpatched default returns different bytes and a non-matching target.
            shadow_gadt = b"let broader_guard = 42\n"
            with open(os.path.join(custom_examples, "broader_guard.gadt"), "wb") as f:
                f.write(shadow_gadt)
            with open(
                os.path.join(custom_examples, "broader_guard.gadti.target"),
                "w",
                encoding="utf-8",
            ) as f:
                f.write(emitted_sig)

            explicit_gadt = b"let broader_guard = 99\n"
            with open(os.path.join(explicit_examples, "broader_guard.gadt"), "wb") as f:
                f.write(explicit_gadt)
            with open(
                os.path.join(explicit_examples, "broader_guard.gadti.target"),
                "w",
                encoding="utf-8",
            ) as f:
                f.write(different_sig)

            def make_fixture(program):
                return {
                    "program": program,
                    "in_suite": "active",
                    "in_manifest": "1",
                    "expected_rejection": "",
                    "must_decide": "0",
                    "flags": "",
                }

            # Patch evaluate.EXAMPLES alone (without mocking run_single or passing examples_dir).
            with mock.patch.object(evaluate, "EXAMPLES", custom_examples):
                row_custom = parity_tally.run_fixture_pair(
                    make_fixture("only_custom_parity"),
                    compiler=compiler,
                    infer_timeout=10,
                    check_timeout=1000,
                )
                row_mismatch = parity_tally.run_fixture_pair(
                    make_fixture("only_custom_mismatch"),
                    compiler=compiler,
                    infer_timeout=10,
                    check_timeout=1000,
                )
                row_shadow = parity_tally.run_fixture_pair(
                    make_fixture("broader_guard"),
                    compiler=compiler,
                    infer_timeout=10,
                    check_timeout=1000,
                )
                row_explicit = parity_tally.run_fixture_pair(
                    make_fixture("broader_guard"),
                    compiler=compiler,
                    infer_timeout=10,
                    check_timeout=1000,
                    examples_dir=explicit_examples,
                )

            for row, expected_bytes, expected_match in (
                (row_custom, custom_gadt, "yes"),
                (row_mismatch, mismatch_gadt, "no"),
                (row_shadow, shadow_gadt, "yes"),
                (row_explicit, explicit_gadt, "no"),
            ):
                self.assertEqual(row["outcome"], "accepts", row)
                self.assertEqual(row["new_outcome"], "accepts", row)
                self.assertEqual(
                    row["fixture_sha256"],
                    hashlib.sha256(expected_bytes).hexdigest(),
                    row,
                )
                self.assertEqual(row["new_target_match"], expected_match, row)

    def test_scope_examples_unions_all_examples_keeping_check_program_flags(self):
        listed = parity_tally.load_fixtures()
        listed_by_name = {row["program"]: row for row in listed}
        all_examples = parity_tally.select_fixtures(listed, scope="examples")
        examples_by_name = {row["program"]: row for row in all_examples}
        disk_examples = sorted(
            entry[:-len(".gadt")]
            for entry in os.listdir(evaluate.EXAMPLES)
            if entry.endswith(".gadt")
            and os.path.isfile(os.path.join(evaluate.EXAMPLES, entry))
        )
        self.assertEqual(sorted(examples_by_name), disk_examples)
        self.assertGreater(len(all_examples), len(listed))
        # Every listed fixture retains its CheckProgramFlags flags and metadata.
        for name, expected in listed_by_name.items():
            self.assertEqual(examples_by_name[name], expected, name)
        # Unlisted examples receive default empty flags and unlisted status.
        unlisted_names = sorted(set(examples_by_name) - set(listed_by_name))
        self.assertIn("zip", unlisted_names)
        for name in unlisted_names:
            self.assertEqual(
                examples_by_name[name],
                {
                    "program": name,
                    "in_suite": "none",
                    "in_manifest": "0",
                    "flags": "",
                    "expected_rejection": "",
                    "must_decide": "0",
                },
                name,
            )
        # Positional selection rejects unlisted examples under scope=all and accepts
        # them under scope=examples.
        with self.assertRaisesRegex(ValueError, "unknown fixture"):
            parity_tally.select_fixtures(listed, scope="all", programs=["zip"])
        picked = parity_tally.select_fixtures(
            listed, scope="examples", programs=["broader_guard", "zip"]
        )
        self.assertEqual([r["program"] for r in picked], ["broader_guard", "zip"])
        self.assertEqual(picked[0], listed_by_name["broader_guard"])
        # Summary counts unlisted examples separately from manifest_only.
        fake_rows = [
            {
                "program": "a", "in_suite": "active", "in_manifest": "1",
                "expected_rejection": "", "outcome": "accepts",
                "new_outcome": "accepts", "new_target_match": "yes",
            },
            {
                "program": "m", "in_suite": "none", "in_manifest": "1",
                "expected_rejection": "", "outcome": "rejects",
                "new_outcome": "rejects", "new_target_match": "",
            },
            {
                "program": "zip", "in_suite": "none", "in_manifest": "0",
                "expected_rejection": "", "outcome": "accepts",
                "new_outcome": "accepts", "new_target_match": "no target",
            },
        ]
        summary = parity_tally.format_summary(fake_rows, scope="examples")
        self.assertIn("active=1, todo=0, manifest_only=1, unlisted=1", summary)
        self.assertIn("unlisted (1): accepts=1", summary)

    def test_slices_cover_every_scope_without_overlap(self):
        listed = parity_tally.load_fixtures()
        for scope in ("all", "manifest", "examples"):
            whole = parity_tally.select_fixtures(listed, scope=scope)
            for n in (1, 2, 3, 7, len(whole)):
                with self.subTest(scope=scope, n=n):
                    parts = [parity_tally.slice_fixtures((k, n), whole)[0][0]
                             for k in range(1, n + 1)]
                    self.assertEqual(
                        sorted(row["program"] for part in parts for row in part),
                        sorted(row["program"] for row in whole))
        for k in (1, 3):
            with self.assertRaisesRegex(ValueError, "2 fixtures are too few for 3 slices"):
                parity_tally.slice_fixtures((k, 3), whole[:2])

    def test_check_slices_accepts_exactly_one_whole_run(self):
        flags = {"broader_guard": "", "eval": "-prefer_guess", "filter": "", "zip": "", "zip2": ""}
        fixtures = [{"program": name, "in_suite": "active", "in_manifest": "1", "flags": text,
                     "expected_rejection": "", "must_decide": "0"} for name, text in flags.items()]

        def fake_tally(selected, **_):
            return [dict(f, outcome="accepts", new_outcome="accepts", new_target_match="yes")
                    for f in selected]

        def write_rows(path, rows, header, **_):
            real_write(path, [{key: row[key] for key in row if key in parity_tally.CSV_COLUMNS}
                              for row in rows], header)

        def main(*argv):
            out, err = io.StringIO(), io.StringIO()
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
                try:
                    status = parity_tally.main(list(argv))
                except SystemExit as e:
                    status = e.code
            return status, out.getvalue(), err.getvalue()

        real_write = parity_tally.write_csv
        with tempfile.TemporaryDirectory(dir=temp_parent()) as scratch:
            compiler = os.path.join(scratch, "invargent")
            Path(compiler).write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
            os.chmod(compiler, 0o755)

            def tally(part, name, *extra):
                path = os.path.join(scratch, name)
                with mock.patch.object(parity_tally, "read_fixture_listing",
                                       return_value=(fixtures, "0" * 64)), \
                     mock.patch.object(parity_tally, "_check_missing_examples"), \
                     mock.patch.object(parity_tally, "run_tally", fake_tally), \
                     mock.patch.object(parity_tally, "write_csv", write_rows):
                    status, _, err = main("--no-build", "--compiler", compiler,
                                          *(["--slice", part] if part else []),
                                          "--out", path, *extra)
                self.assertEqual(status, 0, err)
                return path

            def edit(source, name, old, new):
                text = read_text(source)
                self.assertEqual(text.count(old), 1, (source, old))
                path = os.path.join(scratch, name)
                Path(path).write_text(text.replace(old, new), encoding="utf-8")
                return path

            one, two = tally("1/2", "one.csv"), tally("2/2", "two.csv")
            self.assertEqual([row["program"] for row in read_csv_rows(one)],
                             ["broader_guard", "filter", "zip2"])
            self.assertEqual([row["program"] for row in read_csv_rows(two)], ["eval", "zip"])
            whole = tally("1/1", "whole.csv")
            for paths in ([one, two], [two, one], [whole]):
                status, out, err = main("check-slices", *paths)
                self.assertEqual(status, 0, err)
                self.assertIn(f"Complete: {len(paths)} slices with the 5 fixtures", out)

            last_row = read_text(two).splitlines()[-1]
            for label, paths, message in (
                ("missing", [one], "missing: slice 2/2"),
                ("doubled", [one, two, one], "given more than once: slice 1/2"),
                ("doubled for missing", [one, one], "missing: slice 2/2"),
                ("other N", [one, tally("2/3", "third.csv")], "slices of different wholes"),
                ("whole run", [one, tally(None, "unsliced.csv")], "no tally_slice header line"),
                ("other limit", [one, tally("2/2", "limit.csv", "--infer-timeout", "9")],
                 "limits differs"),
                ("other flags", [one, tally("2/2", "flags.csv", "--add-flag", "-richer_answers")],
                 "add_flags differs"),
                ("lost row", [one, edit(two, "lost.csv", last_row + "\n", "")],
                 "the rows name 4 fixtures, which are not the 5"),
                ("renamed row", [one, edit(two, "renamed.csv", "\nzip,", "\nzap,")],
                 "the rows name 5 fixtures, which are not the 5"),
                ("other count", [edit(whole, "count.csv", " of 5 fixtures", " of 6 fixtures")],
                 "the rows name 5 fixtures, which are not the 6"),
                ("no compiler digest",
                 [edit(whole, "digest.csv", "# compiler_sha256: ", "# compiler: ")],
                 "no compiler_sha256 header line"),
                ("repeated row", [one, edit(two, "repeated.csv", last_row, last_row + "\n" + last_row)],
                 "more than one row for zip"),
                ("other column", [one, edit(two, "column.csv", ",flags,", ",options,")],
                 "the columns differ"),
            ):
                with self.subTest(label):
                    status, out, err = main("check-slices", *paths)
                    self.assertEqual(status, 1, out)
                    self.assertIn(message, err)
                    self.assertNotIn("Complete", out)

            # One clean revision does not vouch for the binary that ran.
            unknown = "invargent: unknown (external --compiler)"
            here, there = (
                edit(path, "clean-" + os.path.basename(path), unknown, "invargent: " + "a" * 40)
                for path in (one, two))
            self.assertEqual(main("check-slices", here, there)[0], 0)
            for key in ("compiler_sha256", "ocaml", "z3"):
                line, = (line for line in read_text(there).splitlines()
                         if line.startswith(f"# {key}: "))
                other = edit(there, key + ".csv", line, f"# {key}: " + "1" * 64)
                for paths in ([here, other], [other, here]):
                    with self.subTest(key):
                        status, out, err = main("check-slices", *paths)
                        self.assertEqual((status, out), (1, ""))
                        self.assertIn(f"error: {key} differs", err)

            # Only slice 2 holds the fixture with the option.
            self.assertEqual(
                [row["flags"] for row in read_csv_rows(
                    tally("1/2", "drop.csv", "--drop-flag", "-prefer_guess"))], ["", "", ""])
            for bad, message in ((["--slice", "0/2"], "bad slice '0/2'"),
                                 (["--slice", "3/2"], "bad slice '3/2'"),
                                 (["--slice", "1/2", "eval"], "takes no fixture names")):
                status, _, err = main("--no-build", *bad)
                self.assertEqual(status, 2, err)
                self.assertIn(message, err)

    def _exact_parity_fakes(self, scratch):
        """Write stand-in base and head compilers whose mode files select their output.

        Returns the two mode paths, the two executables, and `run_cmp`, which
        sets both modes and runs parity_tally.py on the three selected examples.
        """
        def make_fake(name, mode_path):
            path = os.path.join(scratch, name)
            with open(path, "w", encoding="utf-8") as f:
                f.write(
                    f"#!{sys.executable}\n"
                    "import os, sys\n"
                    f"mode = open({mode_path!r}, encoding='utf-8').read().strip()\n"
                    "argv = sys.argv[1:]\n"
                    "if argv == ['-help']:\n"
                    "    print('usage: fake')\n"
                    "    sys.exit(0)\n"
                    "prog = argv[-1][:-5]\n"
                    "no_check = '-no_check' in argv\n"
                    "if mode == 'tool_error':\n"
                    "    print('Checker: solver crashed', file=sys.stderr)\n"
                    "    sys.exit(2)\n"
                    "if prog == 'moving_interval_guard':\n"
                    "    target = open(os.path.join("
                    f"{evaluate.EXAMPLES!r}, prog + '.gadti.target'"
                    "), encoding='utf-8').read()\n"
                    "    if mode == 'exact_ws_diff':\n"
                    "        sig = target + '\\n'\n"
                    "    else:\n"
                    "        sig = target\n"
                    "    with open(prog + '.gadti', 'w', encoding='utf-8', newline='') as out:\n"
                    "        out.write(sig)\n"
                    "    sys.exit(0)\n"
                    "if prog == 'liquid_bsearch_simpler_exact':\n"
                    "    if not no_check:\n"
                    "        if mode == 'checked_flip_undecided':\n"
                    "            print('Checker: [undecided] timeout', file=sys.stderr)\n"
                    "            sys.exit(2)\n"
                    "        print('Checker: [refuted] bad obligation', file=sys.stderr)\n"
                    "        sys.exit(2)\n"
                    "    target = open(os.path.join("
                    f"{evaluate.EXAMPLES!r}, prog + '.gadti.target'"
                    "), encoding='utf-8').read()\n"
                    "    if mode == 'unchecked_exact_diff':\n"
                    "        sig = target + '  \\n'\n"
                    "    elif mode == 'unchecked_token_diff':\n"
                    "        sig = 'val bsearch : Int -> Int\\n'\n"
                    "    else:\n"
                    "        sig = target\n"
                    "    with open(prog + '.gadti', 'w', encoding='utf-8', newline='') as out:\n"
                    "        out.write(sig)\n"
                    "    sys.exit(0)\n"
                    "if prog == 'zip':\n"
                    "    sig = 'val zip : Int -> Int\\n' if mode != 'zip_diff' else 'val zip : Bool -> Bool\\n'\n"
                    "    with open(prog + '.gadti', 'w', encoding='utf-8', newline='') as out:\n"
                    "        out.write(sig)\n"
                    "    sys.exit(0)\n"
                    "print('No answer in num: failed', file=sys.stderr)\n"
                    "sys.exit(2)\n"
                )
            os.chmod(path, 0o755)
            return path

        base_mode = os.path.join(scratch, "base.mode")
        head_mode = os.path.join(scratch, "head.mode")
        with open(base_mode, "w", encoding="utf-8") as f:
            f.write("base")
        with open(head_mode, "w", encoding="utf-8") as f:
            f.write("base")
        base_bin = make_fake("base_invargent", base_mode)
        head_bin = make_fake("head_invargent", head_mode)
        selected = ["moving_interval_guard", "liquid_bsearch_simpler_exact", "zip"]

        def run_cmp(head_m, out_dir=None, base_m="base"):
            with open(base_mode, "w", encoding="utf-8") as f:
                f.write(base_m)
            with open(head_mode, "w", encoding="utf-8") as f:
                f.write(head_m)
            cmd = [
                sys.executable, "-B", PARITY_TALLY_PY,
                "--no-build", "--scope", "examples", "--jobs", "1",
                "--base-compiler", base_bin, "--compiler", head_bin,
            ]
            if out_dir is not None:
                cmd += ["--out", out_dir]
            cmd += selected
            return subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, timeout=30)
        return base_mode, head_mode, base_bin, head_bin, run_cmp

    def test_exact_and_unchecked_interface_hashes_and_compare_base(self):
        # Exercise exact vs normalized interface hashes, checked rejections and
        # unchecked interfaces, reference target digests, --base-compiler, and
        # real git-archive --compare-base in one controlled harness.
        with tempfile.TemporaryDirectory(
            prefix="invargent-parity-exact-", dir=temp_parent()
        ) as scratch:
            base_mode, head_mode, base_bin, head_bin, run_cmp = self._exact_parity_fakes(scratch)

            # 1. Identical base & head across accepted, refuted expected rejection, and unlisted example.
            out_same = os.path.join(scratch, "same-out")
            same = run_cmp("base", out_dir=out_same)
            self.assertEqual(same.returncode, 0, same.stdout + same.stderr)
            self.assertIn("No row differences.", same.stdout)
            head_rows = {r["program"]: r for r in read_csv_rows(os.path.join(out_same, "head.csv"))}

            # Accepted fixture records both normalized and exact hashes plus reference provenance.
            mig = head_rows["moving_interval_guard"]
            with open(
                os.path.join(evaluate.EXAMPLES, "moving_interval_guard.gadti.target"), "rb"
            ) as f:
                mig_target_bytes = f.read()
            self.assertEqual(mig["new_exact_signature_sha256"],
                             hashlib.sha256(mig_target_bytes).hexdigest())
            self.assertEqual(mig["reference_target"], "moving_interval_guard.gadti.target")
            self.assertEqual(mig["reference_sha256"],
                             hashlib.sha256(mig_target_bytes).hexdigest())
            self.assertEqual(mig["new_unchecked_signature_sha256"], "")
            self.assertEqual(mig["new_unchecked_exact_signature_sha256"], "")

            # Refuted expected rejection leaves checked hashes blank and records unchecked hashes + reference.
            ref = head_rows["liquid_bsearch_simpler_exact"]
            with open(
                os.path.join(evaluate.EXAMPLES, "liquid_bsearch_simpler_exact.gadti.target"), "rb"
            ) as f:
                ref_target_bytes = f.read()
            self.assertEqual(ref["outcome"], "checker_refuted")
            self.assertEqual(ref["new_signature_sha256"], "")
            self.assertEqual(ref["new_exact_signature_sha256"], "")
            self.assertEqual(ref["new_target_match"], "yes")
            self.assertEqual(ref["new_unchecked_exact_signature_sha256"],
                             hashlib.sha256(ref_target_bytes).hexdigest())
            self.assertEqual(ref["new_unchecked_signature_sha256"],
                             evaluate.signature_sha256(evaluate.normalize(ref_target_bytes.decode("utf-8"))))
            self.assertEqual(ref["reference_target"], "liquid_bsearch_simpler_exact.gadti.target")
            self.assertEqual(ref["reference_sha256"],
                             hashlib.sha256(ref_target_bytes).hexdigest())

            # Unlisted example without target leaves reference columns blank and records exact hash.
            zrow = head_rows["zip"]
            self.assertEqual(zrow["in_suite"], "none")
            self.assertEqual(zrow["in_manifest"], "0")
            self.assertEqual(zrow["reference_target"], "")
            self.assertEqual(zrow["reference_sha256"], "")
            self.assertEqual(zrow["new_exact_signature_sha256"],
                             hashlib.sha256(b"val zip : Int -> Int\n").hexdigest())

            # 2. Exact whitespace-only change on accepted fixture fails even when normalized hash & target match.
            ws = run_cmp("exact_ws_diff")
            self.assertEqual(ws.returncode, 1, ws.stdout + ws.stderr)
            self.assertIn("moving_interval_guard", ws.stdout)
            self.assertIn("field changed: new_exact_signature_sha256", ws.stdout)
            self.assertNotIn("new_signature_sha256", ws.stdout)

            # 3. Checked rejection flips to undecided -> fails naming the verdict change.
            flip = run_cmp("checked_flip_undecided")
            self.assertEqual(flip.returncode, 1, flip.stdout + flip.stderr)
            self.assertIn("liquid_bsearch_simpler_exact", flip.stdout)
            self.assertIn("verdict changed: outcome ('checker_refuted' -> 'checker_undecided')", flip.stdout)

            # 4. Unchecked interface exact whitespace diff (target_match stays 'yes') -> fails.
            u_ws = run_cmp("unchecked_exact_diff")
            self.assertEqual(u_ws.returncode, 1, u_ws.stdout + u_ws.stderr)
            self.assertIn("liquid_bsearch_simpler_exact", u_ws.stdout)
            self.assertIn("field changed: new_unchecked_exact_signature_sha256", u_ws.stdout)
            self.assertNotIn("new_unchecked_signature_sha256", u_ws.stdout)

            # 5. Unchecked interface token diff -> fails naming unchecked hashes and target_match.
            u_tok = run_cmp("unchecked_token_diff")
            self.assertEqual(u_tok.returncode, 1, u_tok.stdout + u_tok.stderr)
            self.assertIn("liquid_bsearch_simpler_exact", u_tok.stdout)
            self.assertIn("field changed: new_unchecked_signature_sha256", u_tok.stdout)
            self.assertIn("field changed: new_unchecked_exact_signature_sha256", u_tok.stdout)
            self.assertIn("field changed: new_target_match ('yes' -> 'no')", u_tok.stdout)

            # 6. Unlisted example change -> fails naming zip.
            zdiff = run_cmp("zip_diff")
            self.assertEqual(zdiff.returncode, 1, zdiff.stdout + zdiff.stderr)
            self.assertIn("zip\n", zdiff.stdout)
            self.assertIn("field changed: new_exact_signature_sha256", zdiff.stdout)

            # 7. Identical tool error on both sides still exits non-zero.
            both_err = run_cmp("tool_error", base_m="tool_error")
            self.assertEqual(both_err.returncode, 1)
            self.assertIn("tool error on base fixture(s):", both_err.stderr)
            self.assertIn("tool error on head fixture(s):", both_err.stderr)

            # 8. CLI validation conflicts for compare mode. The path and symlink guards have
            # their own tests below.
            file_out = os.path.join(scratch, "not-a-dir.csv")
            with open(file_out, "w", encoding="utf-8") as f:
                f.write("")
            for bad_args, msg in (
                (["--compare-base", "HEAD", "--base-compiler", base_bin], "mutually exclusive"),
                (["--base-compiler", base_bin, "--suite-pass-counts", file_out], "--suite-pass-counts cannot be combined"),
                (["--base-compiler", base_bin, "--out", file_out], "must be a directory path"),
            ):
                with self.subTest(bad_args=bad_args):
                    bad = subprocess.run(
                        [sys.executable, "-B", PARITY_TALLY_PY, "--no-build"] + bad_args,
                        cwd=ROOT, capture_output=True, text=True, timeout=30,
                    )
                    self.assertNotEqual(bad.returncode, 0)
                    self.assertIn(msg, bad.stderr)

        # 9. End-to-end --compare-base REV using git archive in an isolated temp git repository.
        initial_repo_files = {
            "dune-project": "(lang dune 3.0)\n",
            "dune": "",
            "src/InvarGenTTest.ml": "(* placeholder *)\n",
            "bench/programs.tsv": "# placeholder\n",
            "src/version.txt": "v1\n",
            "examples/alpha.gadt": "let a = 1\n",
            "examples/alpha.gadti.target": "val a : Integer 1\n",
            "examples/extra_unlisted.gadt": "let u = 2\n",
        }
        with _temp_git_repo(initial_repo_files, prefix="invargent-compare-base-repo-") as (
            repo, base_rev, _git, write_repo_file
        ), tempfile.TemporaryDirectory(
            prefix="invargent-compare-base-aux-", dir=temp_parent()
        ) as aux_tmp:
            write_repo_file("src/FixtureRegistry.ml", "(* head registry *)\n")
            fake_bin_dir = os.path.join(aux_tmp, "fake-bin")
            os.makedirs(fake_bin_dir)

            # Fake `dune` builds tiny Python scripts for CheckProgramFlags.exe and Main.exe
            # whose behavior depends on `<root>/src/version.txt`.
            fake_dune = os.path.join(fake_bin_dir, "dune")
            with open(fake_dune, "w", encoding="utf-8") as f:
                f.write(
                    f"#!{sys.executable}\n"
                    "import os, sys\n"
                    "args = sys.argv[1:]\n"
                    "root = os.getcwd()\n"
                    "build_dir = os.path.join(root, '_build')\n"
                    "if '--root' in args:\n"
                    "    root = args[args.index('--root') + 1]\n"
                    "root = os.path.realpath(root)\n"
                    "if '--build-dir' in args:\n"
                    "    build_dir = args[args.index('--build-dir') + 1]\n"
                    "out_src = os.path.join(build_dir, 'default', 'src')\n"
                    "os.makedirs(out_src, exist_ok=True)\n"
                    "ver = open(os.path.join(root, 'src', 'version.txt'), encoding='utf-8').read().strip()\n"
                    "cf = os.path.join(out_src, 'CheckProgramFlags.exe')\n"
                    "registry = os.path.join(root, 'src', 'FixtureRegistry.ml')\n"
                    "if not os.path.isfile(registry):\n"
                    "    registry = os.path.join(root, 'src', 'InvarGenTTest.ml')\n"
                    "expected = ['--list', registry, os.path.join(root, 'bench', 'programs.tsv')]\n"
                    "with open(cf, 'w', encoding='utf-8') as out:\n"
                    "    out.write(\n"
                    f"        '#!{sys.executable}\\n'\n"
                    "        'import os, sys\\n'\n"
                    "        'actual = sys.argv[1:2] + [os.path.realpath(path) for path in sys.argv[2:]]\\n'\n"
                    "        'if actual != ' + repr(expected) + ':\\n'\n"
                    "        '    sys.exit(f\"unexpected exporter arguments {sys.argv[1:]!r}\")\\n'\n"
                    "        'print(\"program\\\\tin_suite\\\\tin_manifest\\\\tflags\\\\texpected_rejection\\\\tmust_decide\")\\n'\n"
                    "        'print(\"alpha\\\\tactive\\\\t1\\\\t\\\\t\\\\t0\")\\n'\n"
                    "    )\n"
                    "os.chmod(cf, 0o755)\n"
                    "main_exe = os.path.join(out_src, 'Main.exe')\n"
                    "with open(main_exe, 'w', encoding='utf-8') as out:\n"
                    "    out.write(\n"
                    f"        '#!{sys.executable}\\n'\n"
                    "        'import sys\\n'\n"
                    "        'ver = ' + repr(ver) + '\\n'\n"
                    "        'if sys.argv[-1] == \"-help\": sys.exit(2 * (ver == \"v1\" and bool({\"-v2_only\", \"-reducer_counts\"} & set(sys.argv))))\\n'\n"
                    "        'prog = sys.argv[-1][:-5]\\n'\n"
                    "        'if prog == \"alpha\":\\n'\n"
                    "        '    sig = \"val a : Integer 1\\\\n\" if ver == \"v1\" else \"val a : Integer 2\\\\n\"\\n'\n"
                    "        'else:\\n'\n"
                    "        '    sig = f\"val {prog} : Integer 2\\\\n\"\\n'\n"
                    "        'if \"-prefer_guess\" in sys.argv: sig = f\"val {prog} : Integer 3\\\\n\"\\n'\n"
                    "        'with open(prog + \".gadti\", \"w\", encoding=\"utf-8\", newline=\"\") as f:\\n'\n"
                    "        '    f.write(sig)\\n'\n"
                    "    )\n"
                    "os.chmod(main_exe, 0o755)\n"
                )
            os.chmod(fake_dune, 0o755)

            # Preserve the sanitized git environment from _temp_git_repo and prepend fake_bin_dir.
            env = dict(os.environ, PATH=fake_bin_dir + os.pathsep + os.environ.get("PATH", ""))

            def run_in_repo(argv):
                out_buf, err_buf = io.StringIO(), io.StringIO()
                with mock.patch.dict(os.environ, env, clear=True), \
                     mock.patch.object(evaluate, "EXAMPLES", os.path.join(repo, "examples")), \
                     mock.patch.object(evaluate, "DEV_EXE", os.path.join(repo, "_build", "default", "src", "Main.exe")), \
                     mock.patch.object(parity_tally, "CHECK_FLAGS_EXE", os.path.join(repo, "_build", "default", "src", "CheckProgramFlags.exe")), \
                     mock.patch.object(parity_tally, "FIXTURE_REGISTRY", os.path.join(repo, "src", "FixtureRegistry.ml")), \
                     mock.patch.object(parity_tally, "MANIFEST_PATH", os.path.join(repo, "bench", "programs.tsv")), \
                     contextlib.redirect_stdout(out_buf), \
                     contextlib.redirect_stderr(err_buf):
                    rc = parity_tally.main(argv)
                return rc, out_buf.getvalue(), err_buf.getvalue()

            # Same revision: exits 0 across both listed (alpha) and unlisted (extra_unlisted).
            cmp_out = os.path.join(aux_tmp, "cmp-out")
            rc_same, out_same, err_same = run_in_repo([
                "--compare-base", base_rev, "--scope", "examples", "--jobs", "1", "--out", cmp_out,
            ])
            self.assertEqual(rc_same, 0, out_same + err_same)
            self.assertIn("Paired rows: 2. Unpaired rows: 0.", out_same)
            self.assertIn("No row differences.", out_same)
            base_csv = read_text(os.path.join(cmp_out, "base.csv"))
            head_csv = read_text(os.path.join(cmp_out, "head.csv"))
            listing = (
                b"program\tin_suite\tin_manifest\tflags\texpected_rejection\tmust_decide\n"
                b"alpha\tactive\t1\t\t\t0\n"
            )
            digest_line = "# fixture_listing_sha256: " + hashlib.sha256(listing).hexdigest()
            self.assertIn(digest_line, base_csv.splitlines())
            self.assertIn(digest_line, head_csv.splitlines())
            self.assertIn("# fixture_registry: src/InvarGenTTest.ml", base_csv.splitlines())
            self.assertIn("# fixture_registry: src/FixtureRegistry.ml", head_csv.splitlines())

            # The archived binary and suite revision still match after HEAD moves.
            base_counts = Path(aux_tmp, "base.tsv")
            header = self.suite_header(Path(repo, "_build/default/src/Main.exe"), revision=base_rev)
            base_counts.write_text(header + "new\talpha\tbaseline\t11\t3\n", encoding="utf-8")

            # Change head compiler output + add a new example + remove an old unlisted example.
            write_repo_file("src/version.txt", "v2\n")
            write_repo_file("examples/brand_new.gadt", "let b = 3\n")
            os.remove(os.path.join(repo, "examples", "extra_unlisted.gadt"))
            rc_diff, out_diff, err_diff = run_in_repo([
                "--compare-base", base_rev, "--scope", "examples", "--jobs", "1",
            ])
            self.assertEqual(rc_diff, 1, out_diff + err_diff)
            self.assertIn("alpha", out_diff)
            self.assertIn("field changed: new_exact_signature_sha256", out_diff)
            self.assertIn("Rerun only: brand_new", out_diff)
            self.assertIn("Baseline only: extra_unlisted", out_diff)

            # An added flag reaches both sides: under it the two versions agree on alpha.
            flag_args = ["--compare-base", base_rev, "--scope", "examples", "--jobs", "1",
                         "--out", cmp_out, "alpha"]
            rc, out, err = run_in_repo(["--add-flag", "-prefer_guess"] + flag_args)
            self.assertEqual(rc, 0, out + err)
            for side in ("base.csv", "head.csv"):
                self.assertIn("# add_flags: -prefer_guess",
                              read_text(os.path.join(cmp_out, side)).splitlines())
                self.assertEqual(
                    [row["flags"] for row in read_csv_rows(os.path.join(cmp_out, side))],
                    ["-prefer_guess"])
            rc, out, err = run_in_repo(["--add-flag", "-v2_only"] + flag_args)
            self.assertEqual(rc, 1, out + err)
            self.assertIn("base-src", err)
            self.assertIn("does not accept -v2_only", err)
            rc, out, err = run_in_repo(["--reducer-counts"] + flag_args)
            self.assertEqual(rc, 1, out + err)
            self.assertIn("does not accept -reducer_counts", err)
            rc, out, err = run_in_repo(["--drop-flag", "-prefer_guess"] + flag_args)
            self.assertEqual(rc, 1, out + err)
            self.assertIn("no selected fixture has -prefer_guess", err)

            _git("add", "src", "examples")
            _git("commit", "-m", "change head compiler and fixtures")
            args = ["--compare-base", base_rev, "--scope", "examples", "--jobs", "1",
                    "--cli-pass-counts", "--base-suite-pass-counts", str(base_counts),
                    "--out", cmp_out, "alpha"]
            rc, out, err = run_in_repo(args)
            self.assertEqual(rc, 1, out + err)
            self.assertIn("field changed: new_exact_signature_sha256", out)
            self.assertEqual(read_csv_rows(Path(cmp_out, "base.csv"))[0]["new_max_pass_count"], "3")
            # Even a matching revision cannot authorize a different build.
            other_build = self.suite_header(Path(repo, "_build/default/src/Main.exe"), revision=base_rev)
            base_counts.write_text(other_build + "new\talpha\tbaseline\t11\t3\n", encoding="utf-8")
            rc, out, err = run_in_repo(args)
            self.assertEqual(rc, 1, out + err)
            self.assertIn("suite compiler_sha256 mismatch", err)
            base_counts.write_text(header.replace(base_rev, _git("rev-parse", "HEAD"))
                                   + "new\talpha\tbaseline\t11\t3\n", encoding="utf-8")
            rc, out, err = run_in_repo(args)
            self.assertEqual(rc, 1, out + err)
            self.assertIn("suite revision mismatch", err)

            # Positional selection accepts added or removed fixtures present on only one side,
            # while still failing closed on a name absent from both revisions.
            rc_added, out_added, err_added = run_in_repo([
                "--compare-base", base_rev, "--scope", "examples", "--jobs", "1",
                "alpha", "brand_new",
            ])
            self.assertEqual(rc_added, 1, out_added + err_added)
            self.assertIn("Paired rows: 1. Unpaired rows: 1.", out_added)
            self.assertIn("Rerun only: brand_new", out_added)
            self.assertIn("alpha", out_added)

            rc_removed, out_removed, err_removed = run_in_repo([
                "--compare-base", base_rev, "--scope", "examples", "--jobs", "1",
                "alpha", "extra_unlisted",
            ])
            self.assertEqual(rc_removed, 1, out_removed + err_removed)
            self.assertIn("Paired rows: 1. Unpaired rows: 1.", out_removed)
            self.assertIn("Baseline only: extra_unlisted", out_removed)
            self.assertIn("alpha", out_removed)

            rc_ghost, _, err_ghost = run_in_repo([
                "--compare-base", base_rev, "--scope", "examples", "--jobs", "1",
                "alpha", "not_on_either_side",
            ])
            self.assertEqual(rc_ghost, 1)
            self.assertIn("unknown fixture(s) for scope 'examples': not_on_either_side", err_ghost)

            # The two sides hold different fixtures, yet no pair splits, and the
            # slices of each side are complete, also where one of them has no rows.
            names = {}
            for k in (1, 2):
                out_dir = os.path.join(aux_tmp, f"slice-{k}")
                rc, out, err = run_in_repo([
                    "--compare-base", base_rev, "--scope", "examples", "--jobs", "1",
                    "--slice", f"{k}/2", "--out", out_dir,
                ])
                self.assertEqual(rc, 1, out + err)
                for side in ("base", "head"):
                    path = os.path.join(out_dir, side + ".csv")
                    names[side, k] = [row["program"] for row in read_csv_rows(path)]
            self.assertEqual(names, {
                ("base", 1): ["alpha", "extra_unlisted"], ("head", 1): ["alpha"],
                ("base", 2): [], ("head", 2): ["brand_new"],
            })
            for side in ("base", "head"):
                rc, out, err = run_in_repo(["check-slices"] + [
                    os.path.join(aux_tmp, f"slice-{k}", side + ".csv") for k in (1, 2)])
                self.assertEqual(rc, 0, out + err)
                self.assertIn("Complete: 2 slices with the 2 fixtures of scope examples", out)

            # Invalid base revision fails closed.
            rc_bad, _, err_bad = run_in_repo([
                "--compare-base", "no-such-revision-xyz", "--scope", "examples",
            ])
            self.assertEqual(rc_bad, 1)
            self.assertIn("cannot resolve git revision", err_bad)


    def test_compare_refuses_symlinked_output_destinations(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-parity-exact-", dir=temp_parent()
        ) as scratch:
            _, _, _, head_bin, run_cmp = self._exact_parity_fakes(scratch)
            # Aliased base.csv / head.csv destinations (including case-distinct leaf symlinks
            # such as head.csv -> BASE.csv and symlinks to another file) are refused without
            # risking writes to the live checkout if the guard were ever bypassed.
            disposable_compare = os.path.join(scratch, "compare.py")
            with open(disposable_compare, "w", encoding="utf-8") as f:
                f.write("# disposable compare module copy\n")
            for label, link_name, target in (
                ("same_case_alias", "head.csv", "base.csv"),
                ("mixed_case_alias", "head.csv", "BASE.csv"),
                ("compare_py_alias", "base.csv", disposable_compare),
            ):
                with self.subTest(output_alias=label):
                    alias_dir = os.path.join(scratch, "alias-" + label)
                    os.makedirs(alias_dir)
                    os.symlink(target, os.path.join(alias_dir, link_name))
                    disposable_before = read_text(disposable_compare)
                    alias_proc = run_cmp("exact_ws_diff", out_dir=alias_dir)
                    self.assertEqual(alias_proc.returncode, 1)
                    self.assertIn("refusing symlink destination", alias_proc.stderr)
                    self.assertEqual(read_text(disposable_compare), disposable_before)
                    if link_name == "head.csv":
                        self.assertFalse(os.path.exists(os.path.join(alias_dir, "base.csv")))
            self.assertIsNotNone(
                parity_tally.find_out_input_collision(COMPARE_PY, [], (), head_bin)
            )

    # What a fake compiler run prints; accepting runs write a signature instead.
    REJECTS = "No answer in num: failed\n"
    REFUTED = "Checker: [refuted] bad obligation\n"
    KILLED = "killed"
    UNREACHABLE = float("inf")

    def compare_timed(self, out_dir, base, head):
        """Compare two fake compilers in process, with `--infer-timeout 10`.

        `base` and `head` map a fixture to its checked runs in order, the last
        repeated: `(seconds, answer)`, where the answer is a signature, or
        `REJECTS`, `REFUTED`, `KILLED` or None (exit 0 without `.gadti`). The key
        `(fixture, "-no_check")` holds the unchecked runs. A run past its
        limit times out without waiting. Returns the exit status, stdout, the
        limits each side's runs of a fixture had, and stderr.
        """
        real_run = evaluate.run_split
        os.makedirs(out_dir)
        sides, limits = {}, {"base": collections.defaultdict(list),
                             "head": collections.defaultdict(list)}
        for side, runs in (("base", base), ("head", head)):
            path = os.path.join(os.path.realpath(out_dir), side + "_compiler")
            Path(path).write_text(f"#!/bin/sh\n# {side}\nexit 2\n", encoding="utf-8")
            os.chmod(path, 0o755)
            sides[path] = (side, runs)

        def fake_run(cmd, timeout, cwd=None, stdin=None):
            if cmd[0] not in sides:
                return real_run(cmd, timeout, cwd=cwd, stdin=stdin)
            if not cmd[-1].endswith(".gadt"):
                return (0 if cmd[1:] == ["-help"] else 2), "", "", 0.0
            side, runs = sides[cmd[0]]
            key = cmd[-1][:-len(".gadt")]
            if "-no_check" in cmd:
                key = key, "-no_check"
            seen = limits[side][key]
            seconds, answer = runs[key][min(len(seen), len(runs[key]) - 1)]
            seen.append(timeout)
            if seconds > timeout:
                return None, "", "", timeout
            if answer == self.KILLED:
                return -9, "", "", seconds
            if answer in (self.REJECTS, self.REFUTED):
                return 2, "", answer, seconds
            if answer is not None:
                Path(cwd, cmd[-1] + "i").write_text(answer, encoding="utf-8")
            return 0, "", "", seconds

        base_bin, head_bin = sides
        names = [key for key in base if isinstance(key, str)]
        stdout, stderr = io.StringIO(), io.StringIO()
        with mock.patch.object(evaluate, "run_split", side_effect=fake_run), \
             contextlib.redirect_stdout(stdout), contextlib.redirect_stderr(stderr):
            status = parity_tally.main([
                "--no-build", "--scope", "examples", "--jobs", "1", "--infer-timeout", "10",
                "--base-compiler", base_bin, "--compiler", head_bin,
                "--out", os.path.join(out_dir, "csv"), *names,
            ])
        return status, stdout.getvalue(), limits, stderr.getvalue()

    def test_pair_with_a_one_sided_timeout_is_rerun_once(self):
        ok, other = "val zip : Int -> Int\n", "val zip : Bool -> Bool\n"
        refuted = "liquid_bsearch_simpler_exact"
        unchecked = refuted, "-no_check"
        never = [(self.UNREACHABLE, None)]
        once, twice = [10], [10, 40]
        # base runs, head runs, exit status, limits of the runs, expected and absent output
        cases = {
            "agrees_when_rerun": (
                {"zip": [(5, ok)]}, {"zip": [(15, ok)]}, 0, twice,
                ["Reran zip at 40 s per run: accepts -> timeout, then accepts -> accepts",
                 "No row differences."], ["changed", "ndecided pairs"]),
            "verdict_changed": (
                {"zip": [(15, ok)]}, {"zip": [(5, self.REJECTS)]}, 1, twice,
                ["verdict changed: outcome ('accepts' -> 'rejects')"], ["undecided"]),
            "interface_changed": (
                {"zip": [(5, ok)]}, {"zip": [(15, other)]}, 1, twice,
                ["field changed: new_signature_sha256"], ["undecided"]),
            "still_one_sided": (
                {"zip": [(5, ok)]}, {"zip": never}, 3, twice,
                ["zip: undecided, a run timed out ('accepts' -> 'timeout')",
                 "Undecided pairs: 1."], ["changed", "No row differences."]),
            "both_time_out_when_rerun": (
                {"zip": [(5, ok), (50, ok)]}, {"zip": never}, 3, twice,
                ["zip: undecided, a run timed out ('timeout' -> 'timeout')"], ["changed"]),
            "both_time_out_at_first": (
                {"zip": never}, {"zip": never}, 0, once, ["No row differences."], ["Reran"]),
            "change_without_timeout": (
                {"zip": [(5, ok)]}, {"zip": [(5, self.REJECTS)]}, 1, once,
                ["verdict changed: outcome ('accepts' -> 'rejects')"], ["Reran"]),
            "tool_error_against_timeout": (
                {"zip": never}, {"zip": [(5, None)]}, 1, once,
                ["verdict changed: outcome ('timeout' -> 'tool_error')"], ["Reran"]),
            "killed_run_against_timeout": (
                {"zip": never}, {"zip": [(5, self.KILLED)]}, 1, once,
                ["verdict changed: outcome ('timeout' -> 'killed')"], ["Reran"]),
            "killed_unchecked_run_against_timeout": (
                {refuted: [(5, self.REFUTED)], unchecked: never},
                {refuted: [(5, self.REFUTED)], unchecked: [(5, self.KILLED)]}, 1, once,
                ["field changed: new_target_match ('no answer: timeout' -> 'no answer: killed')"],
                ["Reran"]),
            "undecided_beside_a_change": (
                {"zip": [(5, ok)], "broader_guard": [(5, ok)]},
                {"zip": never, "broader_guard": [(5, self.REJECTS)]}, 1, twice,
                ["zip: undecided", "broader_guard\n",
                 "verdict changed: outcome ('accepts' -> 'rejects')"], ["zip\n"]),
            "unchecked_run_still_one_sided": (
                {refuted: [(5, self.REFUTED)], unchecked: [(5, ok)]},
                {refuted: [(5, self.REFUTED)], unchecked: never}, 3, twice,
                [f"{refuted}: undecided, a run timed out"], ["changed"]),
            "unchecked_run_agrees_when_rerun": (
                {refuted: [(5, self.REFUTED)], unchecked: [(5, ok)]},
                {refuted: [(5, self.REFUTED)], unchecked: [(15, ok)]}, 0, twice,
                ["No row differences."], ["changed", "ndecided pairs"]),
            "verdict_changed_beside_unchecked_timeout": (
                {refuted: [(5, ok)]},
                {refuted: [(5, self.REFUTED)], unchecked: never}, 1, once,
                ["verdict changed: outcome ('accepts' -> 'checker_refuted')"], ["Reran"]),
        }
        with tempfile.TemporaryDirectory(
            prefix="invargent-parity-timeout-", dir=temp_parent()
        ) as scratch:
            for label, (base, head, exit_status, runs, expected, absent) in cases.items():
                with self.subTest(label):
                    out_dir = os.path.join(scratch, label)
                    status, out, limits, err = self.compare_timed(out_dir, base, head)
                    self.assertEqual(status, exit_status, out + err)
                    for text in expected:
                        self.assertIn(text, out)
                    for text in absent:
                        self.assertNotIn(text, out.replace("differences: 0", ""))
                    first = next(iter(base))
                    for side, answers in (("base", base), ("head", head)):
                        self.assertEqual(limits[side][first], runs)
                        if unchecked in answers:
                            self.assertEqual(limits[side][unchecked], runs)
                        # Only the pair that timed out runs again.
                        self.assertLessEqual(len(limits[side].get("broader_guard", [])), 1)
                    csvs = [os.path.join(out_dir, "csv", side) for side in ("base.csv", "head.csv")]
                    for path in csvs:
                        header, _, _ = evaluate.read_csv_with_header(path)
                        meta = evaluate.parse_header_meta(header, ("timeout_reruns", "undecided"))
                        self.assertEqual("timeout_reruns" in meta, runs == twice)
                        self.assertEqual("undecided" in meta, "undecided" in out)
                    # The archived tables compare as they did in the tally.
                    self.assertEqual(run_compare(*csvs, "--fail-on-diff").returncode, exit_status)

    def test_undecided_names_keep_their_separators(self):
        never = [(self.UNREACHABLE, None)]
        with tempfile.TemporaryDirectory(
            prefix="invargent-parity-names-", dir=temp_parent()
        ) as scratch:
            examples = os.path.join(scratch, "examples")
            os.makedirs(examples)
            for name in ("zip", "zip, slow"):
                Path(examples, name + ".gadt").write_text("let x = 0\n", encoding="utf-8")
            out_dir = os.path.join(scratch, "run")
            with mock.patch.object(evaluate, "EXAMPLES", examples):
                status, out, _, err = self.compare_timed(
                    out_dir, {"zip": never, "zip, slow": [(5, "val x : Int\n")]},
                    {"zip": never, "zip, slow": never})
            self.assertEqual(status, 3, out + err)
            self.assertIn("zip, slow: undecided", out)
            self.assertIn("Undecided pairs: 1.", out)
            csvs = [os.path.join(out_dir, "csv", side) for side in ("base.csv", "head.csv")]
            for path in csvs:
                header, _, _ = evaluate.read_csv_with_header(path)
                meta = evaluate.parse_header_meta(header, ("timeout_reruns", "undecided"))
                self.assertEqual(meta, {"timeout_reruns": '40 s per run: ["zip, slow"]',
                                        "undecided": '["zip, slow"]'})
            self.assertEqual(run_compare(*csvs, "--fail-on-diff").returncode, 3)

    def test_equal_tool_errors_fail_the_tally_but_not_the_archived_comparison(self):
        ok = "val zip : Int -> Int\n"
        error = [(5, None)]
        for label, slow, archived in (("undecided", self.UNREACHABLE, 3), ("agrees", 15, 0)):
            with self.subTest(label), tempfile.TemporaryDirectory(
                prefix="invargent-parity-mixed-", dir=temp_parent()
            ) as scratch:
                out_dir = os.path.join(scratch, "run")
                status, out, _, err = self.compare_timed(
                    out_dir, {"zip": [(5, ok)], "broader_guard": error},
                    {"zip": [(slow, ok)], "broader_guard": error})
                self.assertEqual(status, 1, out + err)
                self.assertIn("tool error on base fixture(s): broader_guard", err)
                self.assertIn("tool error on head fixture(s): broader_guard", err)
                csvs = [os.path.join(out_dir, "csv", side) for side in ("base.csv", "head.csv")]
                self.assertEqual(run_compare(*csvs, "--fail-on-diff").returncode, archived)

    def test_undecided_pair_sets_aside_only_unanswered_columns(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-parity-undecided-", dir=temp_parent()
        ) as scratch:
            out_dir = os.path.join(scratch, "run")
            self.compare_timed(out_dir, {"zip": [(5, "val zip : Int -> Int\n")]},
                               {"zip": [(self.UNREACHABLE, None)]})
            base, head = (os.path.join(out_dir, "csv", side) for side in ("base.csv", "head.csv"))
            recorded = read_text(head)
            sha = read_csv_rows(head)[0]["fixture_sha256"]
            for label, old, new, message in (
                ("changed_input", sha, "0" * 64, "input changed: fixture_sha256"),
                ("listed_on_one_side", '# undecided: ["zip"]\n', "",
                 "verdict changed: outcome ('accepts' -> 'timeout')"),
                ("another_rerun_limit", "timeout_reruns: 40 s", "timeout_reruns: 80 s",
                 "Run limits changed: timeout_reruns"),
                ("no_timeout_in_the_row", "timeout,", "rejects,",
                 "verdict changed: outcome ('accepts' -> 'rejects')"),
            ):
                with self.subTest(label):
                    self.assertIn(old, recorded)
                    Path(head).write_text(recorded.replace(old, new), encoding="utf-8")
                    proc = run_compare(base, head, "--fail-on-diff")
                    self.assertEqual(proc.returncode, 1, proc.stdout)
                    self.assertIn(message, proc.stdout)

    def test_compiler_paths_resolve_dotdot_after_symlinks(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-parity-exact-", dir=temp_parent()
        ) as scratch:
            base_mode, head_mode, base_bin, head_bin, _ = self._exact_parity_fakes(scratch)
            # Compiler paths resolve `..` after following symlinks (filesystem traversal order),
            # not syntactically before symlink expansion.
            base_tree = os.path.join(scratch, "trav-base")
            base_sub = os.path.join(base_tree, "subdir")
            cur_tree = os.path.join(scratch, "trav-cur")
            os.makedirs(base_sub)
            os.makedirs(cur_tree)
            shutil.copy(base_bin, os.path.join(base_tree, "Main.exe"))
            shutil.copy(head_bin, os.path.join(cur_tree, "Main.exe"))
            os.symlink(base_sub, os.path.join(cur_tree, "link"))
            with open(base_mode, "w", encoding="utf-8") as f:
                f.write("base")
            with open(head_mode, "w", encoding="utf-8") as f:
                f.write("exact_ws_diff")
            # `trav-cur/link/../Main.exe` denotes `trav-base/Main.exe`, NOT `trav-cur/Main.exe`.
            trav_proc = subprocess.run(
                [
                    sys.executable, "-B", PARITY_TALLY_PY,
                    "--no-build", "--scope", "examples", "--jobs", "1",
                    "--base-compiler", os.path.join(cur_tree, "link", "..", "Main.exe"),
                    "--compiler", os.path.join(cur_tree, "Main.exe"),
                    "moving_interval_guard",
                ],
                cwd=ROOT, capture_output=True, text=True, timeout=30,
            )
            self.assertEqual(trav_proc.returncode, 1, trav_proc.stdout + trav_proc.stderr)
            self.assertIn("field changed: new_exact_signature_sha256", trav_proc.stdout)

    def test_compiler_path_through_broken_symlink_is_refused(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-parity-exact-", dir=temp_parent()
        ) as scratch:
            _, _, _, head_bin, _ = self._exact_parity_fakes(scratch)
            cur_tree = os.path.join(scratch, "trav-cur")
            os.makedirs(cur_tree)
            shutil.copy(head_bin, os.path.join(cur_tree, "Main.exe"))
            # Non-strict realpath would select the executable in trav-cur despite
            # the missing directory in the link target.
            broken = os.path.join(cur_tree, "broken")
            os.symlink("missing/../Main.exe", broken)
            for option, other in (("--compiler", []), ("--base-compiler", ["--compiler", head_bin])):
                with self.subTest(broken_link=option):
                    bad = subprocess.run(
                        [sys.executable, "-B", PARITY_TALLY_PY, "--no-build",
                         option, broken, *other, "moving_interval_guard"],
                        cwd=ROOT, capture_output=True, text=True, timeout=30,
                    )
                    self.assertEqual(bad.returncode, 2, bad.stdout + bad.stderr)
                    self.assertIn(f"{option}: compiler is not an executable file: {broken}", bad.stderr)

    def test_base_compiler_build_aliases_are_refused_before_build(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-parity-exact-", dir=temp_parent()
        ) as scratch:
            _, _, base_bin, head_bin, _ = self._exact_parity_fakes(scratch)
            # --base-compiler pointing to worktree _build / EXE (or a hard link to EXE) without
            # --no-build is refused before dune build, while a multiply-linked EXE still allows
            # an independent --base-compiler binary.
            fake_root = os.path.join(scratch, "build-check-root")
            fake_exe = os.path.join(fake_root, "_build", "default", "src", "Main.exe")
            os.makedirs(os.path.dirname(fake_exe))
            shutil.copy(head_bin, fake_exe)
            exe_symlink = os.path.join(scratch, "exe-symlink")
            os.symlink(fake_exe, exe_symlink)
            exe_hardlink = os.path.join(scratch, "exe-hardlink")
            os.link(fake_exe, exe_hardlink)
            with mock.patch.object(evaluate, "ROOT", fake_root), \
                 mock.patch.object(evaluate, "DEV_EXE", fake_exe):
                for bc_path in (fake_exe, exe_symlink, exe_hardlink):
                    with self.subTest(base_compiler_build_alias=bc_path):
                        err_buf = io.StringIO()
                        with mock.patch.object(
                            parity_tally.subprocess, "run",
                            side_effect=AssertionError("must not invoke dune build"),
                        ), contextlib.redirect_stderr(err_buf):
                            rc_bc = parity_tally.main(["--base-compiler", bc_path, "broader_guard"])
                        self.assertEqual(rc_bc, 1)
                        self.assertIn("worktree build output", err_buf.getvalue())
                # Even though fake_exe has st_nlink == 2 (because of exe_hardlink), an
                # independent base_bin is accepted by _check_base_compiler_build_collision.
                self.assertIsNone(
                    parity_tally._check_base_compiler_build_collision(os.path.realpath(base_bin))
                )


class DoctestTest(unittest.TestCase):
    def test_evaluate_doctests(self):
        result = doctest.testmod(evaluate, verbose=False)
        self.assertGreater(result.attempted, 0)
        self.assertEqual(result.failed, 0)

    def test_parity_tally_doctests(self):
        result = doctest.testmod(parity_tally, verbose=False)
        self.assertGreater(result.attempted, 0)
        self.assertEqual(result.failed, 0)

    def test_evaluate_readers_emit_no_resource_warnings(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-readers-", dir=temp_parent()
        ) as scratch:
            horn = os.path.join(scratch, "p.smt2")
            gadti = os.path.join(scratch, "p.gadti")
            ablation_md = os.path.join(scratch, "ablation.md")
            with open(horn, "w", encoding="utf-8") as f:
                f.write(
                    "; Clauses: 1 rules, 1 queries\n"
                    "; Existential heads: 0\n"
                    "; Quantified bodies: 0\n"
                    "; Entries (-horn_entry any): f\n"
                    "(check-sat)\n"
                )
            with open(gadti, "w", encoding="utf-8") as f:
                f.write("val f : ∀n[0 ≤ n]. Integer n -> Integer n\n")
            with open(ablation_md, "w", encoding="utf-8") as f:
                f.write("# Ablation\n\n- invargent: deadbeef\n\nBody.\n")

            with warnings.catch_warnings(record=True) as caught:
                warnings.simplefilter("always", ResourceWarning)
                evaluate.SOLVERS["spacer"]["stdin"](horn)
                evaluate.SOLVERS["spacer_int"]["stdin"](horn)
                evaluate.root_preconditions(horn, gadti)
                evaluate.clauses_of(horn)
                evaluate.horn_stats(horn)
                evaluate.check_horn_export(horn)
                evaluate.ablation_header(scratch)
                evaluate.liquidhaskell_table()
                evaluate.dsolve_table()
                floor_division.edits("liquid_heapsort", "existential")
                gc.collect()
            resource_warnings = [
                w for w in caught if issubclass(w.category, ResourceWarning)
            ]
            self.assertEqual(
                resource_warnings,
                [],
                "\n".join(str(w.message) for w in resource_warnings),
            )


class ResourceWarningWrapperTest(unittest.TestCase):
    def test_run_bench_raises_on_a_child_that_leaks_a_file(self):
        env = dict(os.environ, PYTHONWARNINGS="error::ResourceWarning")
        real_run = subprocess.run
        with tempfile.TemporaryDirectory(
            prefix="invargent-leak-", dir=temp_parent()
        ) as scratch:
            for leaks in (False, True):
                with self.subTest(leaks=leaks):
                    script = os.path.join(scratch, "child.py")
                    with open(script, "w", encoding="utf-8") as f:
                        f.write("leaked = open(__file__)\ndel leaked\n" if leaks
                                else "with open(__file__):\n    pass\n")
                    procs = []

                    def recording_run(*a, **k):
                        procs.append(real_run(*a, **k))
                        return procs[-1]

                    with mock.patch.object(subprocess, "run", side_effect=recording_run):
                        if leaks:
                            with self.assertRaises(AssertionError) as caught:
                                run_bench(script, [], env)
                            self.assertIn("ResourceWarning: unclosed file ",
                                          str(caught.exception))
                        else:
                            run_bench(script, [], env)
                    self.assertEqual(procs[0].returncode, 0, procs[0].stderr)

    def test_gen_numbers_wrapper_raises_on_unclosed_file_warning(self):
        env = dict(os.environ, PYTHONWARNINGS="error::ResourceWarning")
        with tempfile.TemporaryDirectory(
            prefix="invargent-gen-leak-", dir=temp_parent()
        ) as scratch:
            with open(os.path.join(ROOT, "bench", "results", "results.csv"), "rb") as src:
                raw_csv = src.read()
            proc, _ = _gen_numbers_on_raw(scratch, raw_csv, env=env)
            self.assertEqual(proc.returncode, 0, proc.stderr)

            leaking = os.path.join(scratch, "leaking_gen_numbers.py")
            with open(leaking, "w", encoding="utf-8") as f:
                f.write("leaked = open(__file__, encoding='utf-8')\ndel leaked\n")
            with mock.patch.object(sys.modules[__name__], "GEN_NUMBERS_PY", leaking):
                with self.assertRaises(AssertionError) as caught:
                    _gen_numbers_on_raw(scratch, raw_csv, out_name="out-leak", env=env)
            self.assertIn("ResourceWarning: unclosed file ", str(caught.exception))


class ToolOutputDecodingTest(unittest.TestCase):
    def test_run_split_decodes_invalid_utf8_on_normal_exit(self):
        cmd = [
            sys.executable, "-I", "-c",
            "import sys; "
            "sys.stdout.buffer.write(b'ok \\xff\\r\\nline2\\r'); "
            "sys.stderr.buffer.write(b't10 \\xe2\\x86'); "
            "sys.exit(3)",
        ]
        status, out, err, _ = evaluate.run_split(cmd, 15)
        self.assertEqual(status, 3)
        self.assertEqual(out, "ok \\xff\nline2\n")
        self.assertEqual(err, "t10 \\xe2\\x86")

    def test_run_split_decodes_truncated_utf8_on_timeout(self):
        # Real child: POSIX /bin/sh builtin printf writes the first two bytes
        # of UTF-8 U+2192 plus CRLF without interpreter startup latency, leaves
        # stderr unread (None), and execs sleep so timeout kill closes pipes.
        cmd = [
            "/bin/sh", "-c",
            "printf 't10 \\342\\206\\r\\n'; exec sleep 60",
        ]
        status, out, err, _ = evaluate.run_split(cmd, 2)
        self.assertIsNone(status)
        self.assertEqual(out, "t10 \\xe2\\x86\n")
        self.assertEqual(err, "")

        # Deterministic controls for partial non-UTF-8 on either stream while
        # the other stream is unread (None).
        for raw_out, raw_err, exp_out, exp_err in (
            (b"t10 \xe2\x86\r\n", None, "t10 \\xe2\\x86\n", ""),
            (None, b"err \xff\r\n", "", "err \\xff\n"),
        ):
            with self.subTest(raw_out=raw_out, raw_err=raw_err):
                exc = subprocess.TimeoutExpired(
                    cmd=["x"], timeout=1, output=raw_out, stderr=raw_err
                )
                with mock.patch.object(evaluate.subprocess, "run", side_effect=exc):
                    status2, out2, err2, _ = evaluate.run_split(["x"], 1)
                self.assertIsNone(status2)
                self.assertEqual(out2, exp_out)
                self.assertEqual(err2, exp_err)

    def test_first_line_and_strategies_decode_invalid_utf8(self):
        cmd_out = [
            sys.executable, "-I", "-c",
            "import sys; sys.stdout.buffer.write(b'tool \\xe2\\x86\\x92 \\xff\\r\\nsecond\\n')",
        ]
        self.assertEqual(evaluate.first_line(cmd_out), "tool → \\xff")

        cmd_err = [
            sys.executable, "-I", "-c",
            "import sys; sys.stderr.buffer.write(b'err \\xff\\nline2\\n')",
        ]
        self.assertEqual(evaluate.first_line(cmd_err), "err \\xff")

        with tempfile.TemporaryDirectory(
            prefix="invargent-strat-decode-", dir=temp_parent()
        ) as scratch:
            fake_exe = os.path.join(scratch, "invargent")
            with open(fake_exe, "w", encoding="utf-8") as f:
                f.write(
                    f"#!{sys.executable}\n"
                    "import sys\n"
                    "sys.stdout.buffer.write(b'strat_a \\xe2\\x86\\x92 desc \\xff\\n')\n"
                )
            os.chmod(fake_exe, 0o755)

            csv_path = os.path.join(scratch, "ablation.csv")
            with open(csv_path, "w", encoding="utf-8", newline="") as f:
                f.write("# invargent: deadbeef\n")
                f.write("# strategies: strat_a\n")
                w = csv.writer(f)
                w.writerow(list(evaluate.ABLATION_REQUIRED_COLS))
                w.writerow([
                    "broader_guard", "sprint", "none", "accepts", "0.10",
                    "accepts", "0.10", "reached: strat_a", "", "", "abc", "",
                ])
                w.writerow([
                    "broader_guard", "sprint", "strat_a", "rejects", "0.10",
                    "accepts", "0.10", "t10 → t10", "", "", "abc", "",
                ])

            with mock.patch.object(evaluate, "EXE", fake_exe):
                self.assertEqual(evaluate.strategies(), ["strat_a"])
                evaluate.render_ablation(scratch, ["invargent: deadbeef", "strategies: strat_a"])
            md = evaluate.read_text(os.path.join(scratch, "ablation.md"))
            self.assertIn(r"| strat_a | → desc \\xff |", md)

    def test_invargent_rev_reads_git_output_as_bytes(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-git-bytes-", dir=temp_parent()
        ) as fake_bin:
            fake_git = os.path.join(fake_bin, "git")
            with open(fake_git, "w", encoding="utf-8") as f:
                f.write(
                    f"#!{sys.executable}\n"
                    "import os, sys\n"
                    "if sys.argv[1] == 'rev-parse':\n"
                    "    sys.stdout.buffer.write(b'deadbeef\\n')\n"
                    "elif sys.argv[1] == 'status' and os.environ.get('FAKE_GIT_DIRTY') == '1':\n"
                    "    sys.stdout.buffer.write(b' M src/bad\\xff.ml\\n')\n"
                )
            os.chmod(fake_git, 0o755)
            path_env = fake_bin + os.pathsep + os.environ.get("PATH", "")

            with mock.patch.dict(os.environ, {"PATH": path_env, "FAKE_GIT_DIRTY": "1"}):
                self.assertEqual(evaluate.invargent_rev(), "deadbeef (uncommitted changes)")
            with mock.patch.dict(os.environ, {"PATH": path_env, "FAKE_GIT_DIRTY": "0"}):
                self.assertEqual(evaluate.invargent_rev(), "deadbeef")

    def test_locale_independent_decoding_and_utf8_writers(self):
        probe = textwrap.dedent(
            """\
            import codecs, json, locale, os, sys, tempfile, types
            sys.path.insert(0, sys.argv[1])
            req_loc = sys.argv[2]
            import evaluate

            try:
                locale.setlocale(locale.LC_CTYPE, req_loc)
            except locale.Error as e:
                print(json.dumps({"skipped": True, "reason": str(e)}))
                sys.exit(0)

            enc = locale.getpreferredencoding(False)
            codec = codecs.lookup(enc).name
            if codec == "utf-8":
                print(json.dumps({"skipped": True, "reason": f"UTF-8 ({enc})"}))
                sys.exit(0)

            echo_cmd = [
                sys.executable, "-I", "-c",
                "import sys; "
                "sys.stdout.buffer.write(b't10 \\\\xe2\\\\x86\\\\x92 t10\\\\n'); "
                "sys.stdout.buffer.write(sys.stdin.buffer.read())",
            ]
            status, out, err, _ = evaluate.run_split(echo_cmd, 15, stdin="\\u2200\\n")
            ver_cmd = [
                sys.executable, "-I", "-c",
                "import sys; sys.stdout.buffer.write(b'v1 \\\\xe2\\\\x86\\\\x92 2\\\\n')",
            ]
            ver = evaluate.first_line(ver_cmd)

            with tempfile.TemporaryDirectory() as out_dir:
                args = types.SimpleNamespace(
                    out=out_dir, ablation_full=False, infer_timeout=10, jobs=1
                )
                rows = [("broader_guard", "sprint", "", "", "")]
                base = {
                    "broader_guard": {
                        "verdict": "accepts", "time": 0.1,
                        "reached": ["strat_a"], "budget_hints": [],
                    }
                }
                cells = {
                    ("broader_guard", "strat_a"): (
                        "rejects",
                        {
                            "verdict": "rejects", "time": 0.1,
                            "detail": "t10 \\u2192 t10", "budget_hints": [],
                        },
                    )
                }
                evaluate.write_ablation(
                    rows, ["strat_a"], base, cells, args, ["invargent: deadbeef"],
                    hashes={"broader_guard": "abc"},
                )
                with open(os.path.join(out_dir, "ablation.csv"), "rb") as f:
                    csv_bytes = f.read()

            print(json.dumps({
                "skipped": False,
                "encoding": enc,
                "codec": codec,
                "status": status,
                "out": out,
                "err": err,
                "ver": ver,
                "csv_has_utf8_arrow": "t10 \\u2192 t10".encode("utf-8") in csv_bytes,
            }))
            """
        )
        tested_c = False
        for loc, expected_codec in (("C", "ascii"), ("en_US.ISO8859-1", "iso8859-1")):
            with self.subTest(locale=loc):
                env = _locale_env(loc)
                proc = subprocess.run(
                    [sys.executable, "-B", "-c", probe, BENCH_DIR, loc],
                    cwd=ROOT, env=env, capture_output=True, text=True, timeout=30,
                )
                self.assertEqual(proc.returncode, 0, proc.stderr)
                payload = json.loads(proc.stdout)
                if payload["skipped"]:
                    self.assertNotEqual(
                        loc, "C",
                        f"C locale unexpectedly skipped ({payload.get('reason')})",
                    )
                    continue
                if loc == "C":
                    tested_c = True
                self.assertEqual(payload["codec"], expected_codec)
                self.assertEqual(payload["status"], 0)
                self.assertEqual(payload["out"], "t10 → t10\n∀\n")
                self.assertEqual(payload["err"], "")
                self.assertEqual(payload["ver"], "v1 → 2")
                self.assertTrue(payload["csv_has_utf8_arrow"])
        self.assertTrue(tested_c)

    def _text_io_ast_violations(self, path):
        tree = ast.parse(evaluate.read_text(path), filename=path)
        parents = {}
        for parent in ast.walk(tree):
            for child in ast.iter_child_nodes(parent):
                parents[child] = parent

        violations = []
        subproc_fns = {"run", "Popen", "check_output", "check_call", "call"}
        forbidden_subproc_kw = {"text", "universal_newlines", "encoding", "errors"}

        for node in ast.walk(tree):
            if not isinstance(node, ast.Call):
                continue
            if isinstance(node.func, ast.Name) and node.func.id == "open":
                parent = parents.get(node)
                if not (isinstance(parent, ast.withitem) and parent.context_expr is node):
                    violations.append(f"L{node.lineno}: open() outside with statement")
                mode_node = node.args[1] if len(node.args) >= 2 else None
                for kw in node.keywords:
                    if kw.arg == "mode":
                        mode_node = kw.value
                is_binary = (
                    isinstance(mode_node, ast.Constant)
                    and isinstance(mode_node.value, str)
                    and "b" in mode_node.value
                )
                if not is_binary:
                    enc_kw = next((kw for kw in node.keywords if kw.arg == "encoding"), None)
                    if enc_kw is None:
                        violations.append(f"L{node.lineno}: open() without encoding=")
                    elif isinstance(enc_kw.value, ast.Constant):
                        val = enc_kw.value.value
                        if not isinstance(val, str) or codecs.lookup(val).name != "utf-8":
                            violations.append(
                                f"L{node.lineno}: open() with non-UTF-8 encoding={val!r}"
                            )
            elif (
                isinstance(node.func, ast.Attribute)
                and isinstance(node.func.value, ast.Name)
                and node.func.value.id == "subprocess"
                and node.func.attr in subproc_fns
            ):
                bad = sorted(
                    kw.arg for kw in node.keywords if kw.arg in forbidden_subproc_kw
                )
                if bad:
                    violations.append(
                        f"L{node.lineno}: subprocess.{node.func.attr}() with {', '.join(bad)}"
                    )
        return violations

    def test_evaluate_has_no_locale_default_text_io_ast(self):
        """Static guard over the closed four-script allowlist.

        Inspects only `bench/evaluate.py`, `bench/parity_tally.py`,
        `bench/liquid/check.py`, and `doc/icfp27/gen_numbers.py`. For every
        direct `open(...)` call, requires it to be the context expression of a
        `with` item and, unless its mode is a string literal containing 'b',
        requires an `encoding` keyword whose literal value (when constant) is
        UTF-8. For every `subprocess.{run,Popen,check_output,check_call,call}`
        call, forbids `text`, `universal_newlines`, `encoding`, and `errors`
        keywords so captured tool output decodes through `decode_output`.
        Deliberately does not inspect other modules, `pathlib.Path` I/O,
        dynamic wrappers around `open`/`subprocess`, or non-literal encoding
        expressions.
        """
        allowlist = (
            EVALUATE_PY,
            PARITY_TALLY_PY,
            LIQUID_CHECK_PY,
            GEN_NUMBERS_PY,
        )
        for path in allowlist:
            with self.subTest(path=os.path.relpath(path, ROOT)):
                violations = self._text_io_ast_violations(path)
                self.assertEqual(violations, [], "\n".join(violations))

    def test_parity_tally_load_fixtures_decodes_utf8_and_invalid_bytes(self):
        probe = textwrap.dedent(
            r"""
            import json, os, sys, tempfile
            sys.path.insert(0, sys.argv[1])
            import parity_tally

            with tempfile.TemporaryDirectory() as scratch:
                ok_exe = os.path.join(scratch, "ok_flags")
                with open(ok_exe, "w", encoding="utf-8") as f:
                    f.write(
                        f"#!{sys.executable}\n"
                        "import sys\n"
                        "sys.stdout.buffer.write("
                        "b'program\\tin_suite\\tin_manifest\\tflags\\texpected_rejection\\tmust_decide\\r\\n'"
                        "b'demo\\tactive\\t1\\t\\tnote \\xe2\\x86\\x92 \\xff\\t0\\r\\n')\n"
                    )
                os.chmod(ok_exe, 0o755)
                rows = parity_tally.load_fixtures(
                    check_flags_exe=ok_exe, suite_path="s", manifest_path="m"
                )

                bad_exe = os.path.join(scratch, "bad_flags")
                with open(bad_exe, "w", encoding="utf-8") as f:
                    f.write(
                        f"#!{sys.executable}\n"
                        "import sys\n"
                        "sys.stderr.buffer.write(b'boom \\xe2\\x86\\x92 \\xff\\n')\n"
                        "sys.exit(2)\n"
                    )
                os.chmod(bad_exe, 0o755)
                err_msg = None
                try:
                    parity_tally.load_fixtures(
                        check_flags_exe=bad_exe, suite_path="s", manifest_path="m"
                    )
                except RuntimeError as exc:
                    err_msg = str(exc)

            print(json.dumps({"rows": rows, "err_msg": err_msg}))
            """
        )
        env = _locale_env("C")
        proc = subprocess.run(
            [sys.executable, "-B", "-c", probe, BENCH_DIR],
            cwd=ROOT, env=env, capture_output=True, text=True, timeout=30,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        payload = json.loads(proc.stdout)
        self.assertEqual(len(payload["rows"]), 1)
        self.assertEqual(payload["rows"][0]["expected_rejection"], "note → \\xff")
        self.assertIn("boom → \\xff", payload["err_msg"])

    def test_liquid_overview_preserves_measure_and_data(self):
        from liquid import check

        lines = [
            "{-@ measure height @-}",
            "{-@ data Tree = Leaf",
            "              | Node { h :: Nat }",
            "  @-}",
            "{-@ height :: Tree -> Nat @-}",
        ]
        self.assertEqual(list(check.annotations("Overview.AvlTree", lines)), [4])

    def test_liquid_check_closes_files_and_uses_utf8(self):
        probe = textwrap.dedent(
            r"""
            import contextlib, gc, importlib.util, io, json, os, sys, tempfile
            from pathlib import Path
            spec = importlib.util.spec_from_file_location("liquid_check", sys.argv[1])
            check = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(check)

            with tempfile.TemporaryDirectory() as scratch:
                root = Path(scratch)
                here = root / "liquid"
                src = here / "src"
                src.mkdir(parents=True)
                (here / "Blind").mkdir()
                for name in ("cabal.project", "cabal.project.freeze", "invargent-liquid-ports.cabal"):
                    (here / name).touch()
                for lib in ("Arr", "Mat", "Ext"):
                    (src / (lib + ".hs")).touch()
                original = "-- \u2200x \u2192 x\n{-@ f :: Int -> Int @-}\nf x = x\n"
                extra = "{-@ g :: Int -> Int @-}\ng x = x\n"
                first = src / "Demo.hs"
                second = here / "Blind" / "Demo.hs"
                first.write_text(original + extra, encoding="utf-8")
                second.write_text(original, encoding="utf-8")

                cabal = root / "cabal"
                cabal.write_text(
                    f"#!{sys.executable}\n"
                    "import sys\n"
                    "from pathlib import Path\n"
                    "for i, (name, file, n) in enumerate([('Demo','src/Demo.hs',2),"
                    " ('Blind.Demo','Blind/Demo.hs',1)],1):\n"
                    "    body = Path(file).read_text(encoding='utf-8')\n"
                    "    assert '\\u2200x \\u2192 x' in body\n"
                    "    print(f'[{i} of 2] Compiling {name}', flush=True)\n"
                    "    sys.stderr.buffer.write(b'\\xe2\\x86\\x92 \\xff\\n')\n"
                    "    if body.count('{-@') < n:\n"
                    "        sys.exit('LIQUID: UNSAFE')\n"
                    "    print('\\x1b[32mLIQUID: SAFE\\x1b[0m')\n",
                    encoding="utf-8")
                cabal.chmod(0o755)
                os.environ["PATH"] = scratch + os.pathsep + os.environ.get("PATH", "")

                check.HERE = here
                check.PORTS = ("Demo",)
                check.OVERVIEW = ()
                with contextlib.redirect_stdout(io.StringIO()):
                    check.main()
                gc.collect()
                assert first.read_bytes() == (original + extra).encode("utf-8")
                assert second.read_bytes() == original.encode("utf-8")
                table = root / "liquidhaskell.tsv"
                published = table.read_bytes()
                # Redundant in the blind port. The last good table must survive.
                second.write_text(original + extra, encoding="utf-8")
                try:
                    with contextlib.redirect_stderr(io.StringIO()):
                        check.main()
                except SystemExit as e:
                    assert "Blind.Demo: expected UNSAFE" in str(e)
                else:
                    raise AssertionError("accepted a redundant signature")
                assert table.read_bytes() == published
                print(json.dumps(published.decode("utf-8")))
            """
        )
        env = _locale_env("C")
        env["PYTHONWARNINGS"] = "error::ResourceWarning"
        proc = subprocess.run(
            [sys.executable, "-B", "-c", probe, LIQUID_CHECK_PY],
            cwd=ROOT, env=env, capture_output=True, text=True, timeout=30,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertNotIn("ResourceWarning", proc.stderr)
        self.assertIn("Demo: SAFE, 2 deletions", proc.stderr)
        self.assertIn("Blind.Demo: SAFE, 1 deletions", proc.stderr)
        self.assertIn("liquid_demo\tBlind.Demo\tSAFE\t1\tyes\t2\t1\n", json.loads(proc.stdout))

    def test_read_text_reads_utf8_under_c_locale(self):
        self.assertIs(read_text, evaluate.read_text)
        probe = textwrap.dedent(
            r"""
            import json, os, sys, tempfile
            sys.path.insert(0, sys.argv[1])
            import evaluate
            with tempfile.TemporaryDirectory() as scratch:
                p = os.path.join(scratch, "sample.txt")
                with open(p, "w", encoding="utf-8") as f:
                    f.write("\u2200n. n \u2192 n\n")
                print(json.dumps({"text": evaluate.read_text(p)}))
            """
        )
        env = _locale_env("C")
        proc = subprocess.run(
            [sys.executable, "-B", "-c", probe, BENCH_DIR],
            cwd=ROOT, env=env, capture_output=True, text=True, timeout=30,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertEqual(json.loads(proc.stdout)["text"], "∀n. n → n\n")


@contextlib.contextmanager
def _temp_git_repo(initial_files, *, prefix="invargent-rev-"):
    git_env = {
        k: v for k, v in os.environ.items()
        if not k.startswith("GIT_")
    }
    git_env["GIT_CONFIG_GLOBAL"] = os.devnull
    git_env["GIT_CONFIG_SYSTEM"] = os.devnull
    git_env["GIT_CONFIG_NOSYSTEM"] = "1"
    with tempfile.TemporaryDirectory(prefix=prefix, dir=temp_parent()) as repo:
        def git(*args):
            proc = subprocess.run(
                ["git", *args],
                cwd=repo,
                env=git_env,
                capture_output=True,
                text=True,
                check=True,
            )
            return proc.stdout.strip()

        def write_file(rel, content):
            path = os.path.join(repo, rel)
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open(path, "w", encoding="utf-8", newline="") as f:
                f.write(content)
            return path

        git("init")
        git("config", "user.email", "test@example.com")
        git("config", "user.name", "Test")
        for rel, content in initial_files.items():
            write_file(rel, content)
        git("add", ".")
        git("commit", "-m", "initial")
        head = git("rev-parse", "HEAD")
        with mock.patch.dict(os.environ, git_env, clear=True), \
             mock.patch.object(evaluate, "ROOT", repo):
            yield repo, head, git, write_file


class InvargentRevScopeTest(unittest.TestCase):
    """Tests for evaluate.invargent_rev() dirty-tree detection."""

    _temp_git_repo = staticmethod(_temp_git_repo)

    def test_invargent_rev_checks_compiler_harness_and_corpus(self):
        initial = {
            ".gitignore": "/examples/*.ml\n",
            "dune": "v1\n",
            "dune-project": "v1\n",
            "src/Main.ml": "v1\n",
            "bench/evaluate.py": "v1\n",
            "bench/programs.tsv": "v1\n",
            "bench/results/ablation.csv": "v1\n",
            "examples/a.gadt": "v1\n",
            "doc/paper.tex": "v1\n",
        }
        with self._temp_git_repo(initial, prefix="invargent-rev-scope-") as (
            repo, head, git, write_file
        ):
            dirty = f"{head} (uncommitted changes)"
            self.assertEqual(evaluate.invargent_rev(), head)

            for rel in (
                "src/Main.ml",
                "dune",
                "dune-project",
                "bench/evaluate.py",
                "bench/programs.tsv",
                "examples/a.gadt",
            ):
                with self.subTest(modified=rel):
                    write_file(rel, "v2\n")
                    try:
                        self.assertEqual(evaluate.invargent_rev(), dirty)
                    finally:
                        git("checkout", "--", rel)
                    self.assertEqual(evaluate.invargent_rev(), head)

            # Staged edits in bench/ must also mark the revision dirty.
            with self.subTest(staged="bench/programs.tsv"):
                write_file("bench/programs.tsv", "v2\n")
                git("add", "bench/programs.tsv")
                try:
                    self.assertEqual(evaluate.invargent_rev(), dirty)
                finally:
                    git("reset", "--hard", "HEAD")
                self.assertEqual(evaluate.invargent_rev(), head)

            # Untracked files in evaluated trees still mark dirty even
            # when user git config hides untracked files by default.
            git("config", "status.showUntrackedFiles", "no")
            for rel in (
                "examples/a_exact.gadt",
                "bench/floor/a.existential.edit.gadt",
                "bench/results_extra.py",
            ):
                with self.subTest(untracked=rel):
                    path = write_file(rel, "extra\n")
                    try:
                        self.assertEqual(evaluate.invargent_rev(), dirty)
                    finally:
                        os.remove(path)
                    self.assertEqual(evaluate.invargent_rev(), head)

            # Custom --out inside bench/ (including glob metacharacters)
            # excludes only the mode's own generated output filenames,
            # leaving unrelated files in the same directory flagged.
            for custom_rel in ("bench/run-a", "bench/run[1]"):
                with self.subTest(custom_out=custom_rel):
                    custom_dir = os.path.join(repo, custom_rel)
                    excludes = evaluate.output_artifact_paths(
                        custom_dir, ("ablation.csv", "ablation.md"),
                    )
                    write_file(os.path.join(custom_rel, "ablation.csv"), "a\n")
                    write_file(os.path.join(custom_rel, "ablation.md"), "b\n")
                    try:
                        self.assertEqual(evaluate.invargent_rev(), dirty)
                        self.assertEqual(
                            evaluate.invargent_rev(exclude_paths=excludes),
                            head,
                        )
                        unrelated = write_file(
                            os.path.join(custom_rel, "unrelated.py"), "x\n"
                        )
                        try:
                            self.assertEqual(
                                evaluate.invargent_rev(exclude_paths=excludes),
                                dirty,
                            )
                        finally:
                            os.remove(unrelated)
                    finally:
                        shutil.rmtree(custom_dir)
                    self.assertEqual(evaluate.invargent_rev(), head)

            # Generated outputs in bench/results/, ignored artifacts under
            # examples/, and unrelated docs leave the revision clean.
            write_file("bench/results/ablation.csv", "updated\n")
            extra_out = write_file("bench/results/export_only.csv", "new\n")
            ignored_ml = write_file("examples/a.ml", "(* generated *)\n")
            write_file("doc/paper.tex", "v2\n")
            try:
                self.assertEqual(evaluate.invargent_rev(), head)
            finally:
                os.remove(extra_out)
                os.remove(ignored_ml)
                git("checkout", "--", "bench/results/ablation.csv", "doc/paper.tex")

    def test_invargent_rev_symlink_exclusions(self):
        initial = {
            "src/Main.ml": "v1\n",
            "bench/evaluate.py": "v1\n",
            "bench/subdir/keep": "v1\n",
            "bench/run-a/ablation.csv": "tracked\n",
        }
        with self._temp_git_repo(initial, prefix="invargent-rev-symlink-") as (
            repo, _initial_head, git, write_file
        ), tempfile.TemporaryDirectory(
            prefix="invargent-rev-outside-", dir=temp_parent()
        ) as outside:
            # Commit a leaf symlink pointing at bench/evaluate.py and an in-repo
            # symlink pointing outside, so neither link itself dirties git status.
            link_dir = os.path.join(repo, "bench", "run-link")
            os.makedirs(link_dir)
            os.symlink(
                os.path.join("..", "evaluate.py"),
                os.path.join(link_dir, "ablation.csv"),
            )
            outside_sub = os.path.join(outside, "work", "subdir")
            os.makedirs(outside_sub)
            os.symlink(outside_sub, os.path.join(repo, "out-link"))
            git("add", "bench/run-link/ablation.csv", "out-link")
            git("commit", "-m", "add symlinks")
            head = git("rev-parse", "HEAD")
            dirty = f"{head} (uncommitted changes)"
            self.assertEqual(evaluate.invargent_rev(), head)

            # A committed leaf symlink at an excluded output path must not
            # exempt edits to its target.
            with self.subTest(case="committed-leaf-symlink"):
                write_file("bench/evaluate.py", "v2\n")
                try:
                    excludes = evaluate.output_artifact_paths(
                        link_dir, ("ablation.csv", "ablation.md"),
                    )
                    self.assertEqual(
                        evaluate.invargent_rev(exclude_paths=excludes), dirty
                    )
                finally:
                    git("checkout", "--", "bench/evaluate.py")
                self.assertEqual(evaluate.invargent_rev(), head)

            # Outside symlink into checkout followed by `..` writes into
            # checkout/bench/run-b, so those outputs must be excluded.
            with self.subTest(case="outside-symlink-dotdot-into-checkout"):
                in_link = os.path.join(outside, "in-link")
                os.symlink(os.path.join(repo, "bench", "subdir"), in_link)
                out_via_link = os.path.join(in_link, "..", "run-b")
                excludes = evaluate.output_artifact_paths(
                    out_via_link, ("ablation.csv", "ablation.md"),
                )
                write_file("bench/run-b/ablation.csv", "a\n")
                write_file("bench/run-b/ablation.md", "b\n")
                try:
                    self.assertEqual(evaluate.invargent_rev(), dirty)
                    self.assertEqual(
                        evaluate.invargent_rev(exclude_paths=excludes), head
                    )
                finally:
                    shutil.rmtree(os.path.join(repo, "bench", "run-b"))
                self.assertEqual(evaluate.invargent_rev(), head)

            # In-checkout symlink pointing outside followed by `..` resolves
            # outside the checkout, so it must not exempt checkout/bench/run-a.
            with self.subTest(case="checkout-symlink-dotdot-outside"):
                out_via_link = os.path.join(repo, "out-link", "..", "bench", "run-a")
                excludes = evaluate.output_artifact_paths(
                    out_via_link, ("ablation.csv", "ablation.md"),
                )
                write_file("bench/run-a/ablation.csv", "edited\n")
                try:
                    self.assertEqual(
                        evaluate.invargent_rev(exclude_paths=excludes), dirty
                    )
                finally:
                    git("checkout", "--", "bench/run-a/ablation.csv")
                self.assertEqual(evaluate.invargent_rev(), head)

    def test_invargent_rev_unknown_outside_checkout(self):
        def recorded():
            header = evaluate.parse_header_meta(evaluate.toolchain())
            return header["invargent"]

        with self._temp_git_repo({"src/Main.ml": "v1\n"}) as (
            repo, head, git, write_file
        ), tempfile.TemporaryDirectory(
            prefix="invargent-no-git-", dir=temp_parent()
        ) as plain:
            self.assertEqual(recorded(), head)
            self.assertEqual(unbuilt_revision(), head + evaluate.UNVERIFIED_REV)

            with self.subTest(case="no repository"), \
                 mock.patch.dict(os.environ, {"GIT_CEILING_DIRECTORIES": os.path.dirname(plain)}), \
                 mock.patch.object(evaluate, "ROOT", plain):
                self.assertEqual(recorded(), "unknown")

            # Neither a clean nor a dirty enclosing repository describes the tree.
            write_file("artifact/src/Main.ml", "v1\n")
            with mock.patch.object(evaluate, "ROOT", os.path.join(repo, "artifact")):
                with self.subTest(case="untracked in an unrelated repository"):
                    self.assertEqual(recorded(), "unknown")
                git("add", ".")
                git("commit", "-m", "vendor the artifact")
                with self.subTest(case="committed in an unrelated repository"):
                    self.assertEqual(recorded(), "unknown")

            bare = os.path.join(plain, "bare.git")
            git("clone", "--bare", repo, bare)
            in_bare = os.path.join(bare, "artifact")
            os.mkdir(in_bare)
            with self.subTest(case="inside a bare repository"), \
                 mock.patch.object(evaluate, "ROOT", in_bare):
                self.assertEqual(recorded(), "unknown")

            for name in ("\nartifact", "true\n\n" + "a" * 40, "empty-git"):
                nested = os.path.join(repo, name)
                os.mkdir(nested)
                if name == "empty-git":
                    os.mkdir(os.path.join(nested, ".git"))
                with self.subTest(case=name), \
                     mock.patch.object(evaluate, "ROOT", nested):
                    self.assertEqual(recorded(), "unknown")

            linked = os.path.join(plain, "linked")
            git("worktree", "add", "--detach", linked, head)
            with self.subTest(case="linked worktree"), \
                 mock.patch.object(evaluate, "ROOT", linked):
                self.assertEqual(recorded(), head)

            with self.subTest(case="git not installed"), \
                 mock.patch.dict(os.environ, {"PATH": plain}):
                self.assertEqual(evaluate.invargent_rev(), "unknown")

    def test_header_matches_head_never_matches_unknown(self):
        with self._temp_git_repo({"sub/keep": "v1\n"}) as (repo, head, _git, _write):
            self.assertTrue(evaluate.header_matches_head([f"invargent: {head}"]))
            with mock.patch.object(evaluate, "ROOT", os.path.join(repo, "sub")):
                self.assertFalse(evaluate.header_matches_head(["invargent: unknown"]))

    def test_invargent_rev_fails_closed_on_git_status_error(self):
        with tempfile.TemporaryDirectory(
            prefix="invargent-git-err-", dir=temp_parent()
        ) as fake_bin:
            fake_git = os.path.join(fake_bin, "git")
            with open(fake_git, "w", encoding="utf-8") as f:
                f.write(
                    f"#!{sys.executable}\n"
                    "import sys\n"
                    "if sys.argv[1] == 'rev-parse':\n"
                    "    sys.stdout.buffer.write(b'deadbeef\\n')\n"
                    "elif sys.argv[1] == 'status':\n"
                    "    sys.exit(128)\n"
                )
            os.chmod(fake_git, 0o755)
            path_env = fake_bin + os.pathsep + os.environ.get("PATH", "")
            with mock.patch.dict(os.environ, {"PATH": path_env}):
                self.assertEqual(
                    evaluate.invargent_rev(), "deadbeef (uncommitted changes)"
                )

    def test_recheck_accepts_custom_out_inside_bench(self):
        initial = {
            "src/Main.ml": "()\n",
            "bench/evaluate.py": "# harness\n",
            "bench/subdir/keep": "v1\n",
            "examples/demo.gadt": "let x = 1\n",
        }
        with self._temp_git_repo(initial, prefix="invargent-recheck-custom-out-") as (
            repo, head, _git, write_file
        ), tempfile.TemporaryDirectory(
            prefix="invargent-recheck-link-", dir=temp_parent()
        ) as outside:
            fake_exe = os.path.join(repo, "_build", "invargent")
            os.makedirs(os.path.dirname(fake_exe), exist_ok=True)
            with open(fake_exe, "wb") as f:
                f.write(b"#!/bin/sh\necho release\n")
            os.chmod(fake_exe, 0o755)
            bin_hash = evaluate.file_sha256(fake_exe)
            box = evaluate.current_box()

            custom_dir = os.path.join(repo, "bench", "run-a")
            os.makedirs(custom_dir)
            csv_path = os.path.join(custom_dir, "ablation.csv")
            write_file("bench/run-a/ablation.md", "# Ablation\n")
            in_link = os.path.join(outside, "in-link")
            os.symlink(os.path.join(repo, "bench", "subdir"), in_link)
            csv_via_link = os.path.join(in_link, "..", "run-a", "ablation.csv")

            with mock.patch.object(evaluate, "EXAMPLES", os.path.join(repo, "examples")), \
                 mock.patch.object(evaluate, "EXE", fake_exe), \
                 mock.patch.object(evaluate, "strategies", return_value=["strat_a"]):
                _, fixture_hash = evaluate.read_fixture("demo")
                with open(csv_path, "w", encoding="utf-8", newline="") as f:
                    for line in (
                        f"invargent: {head}",
                        f"compiler_sha256: {bin_hash}",
                        "profile: release",
                        f"box: {box}",
                        "strategies: strat_a",
                        "ablation_flags: " + " ".join(evaluate.ABLATION_FLAGS),
                        "ablation_mode: reached",
                        "limit: InvarGenT 180 s per run, 1 runs in parallel",
                    ):
                        f.write(f"# {line}\n")
                    w = csv.DictWriter(f, fieldnames=list(evaluate.ABLATION_REQUIRED_COLS))
                    w.writeheader()
                    w.writerow({
                        "program": "demo",
                        "tier": "sprint",
                        "strategy": "none",
                        "outcome": "accepts",
                        "time": "0.01",
                        "baseline": "accepts",
                        "baseline_time": "0.01",
                        "detail": "reached: strat_a",
                        "budget_hints": "",
                        "flags": "",
                        "fixture_sha256": fixture_hash,
                        "tags": "",
                    })

                by_name = {"demo": ("demo", "sprint", "", "", "")}
                evaluate.verify_ablation_inputs(csv_path, by_name)
                evaluate.verify_ablation_inputs(csv_via_link, by_name)

                # The digest ties a recheck to the binary that --no-build ran, but the
                # rest of the checkout must still be at the recorded commit.
                clean = read_text(csv_path)
                for revision, refused in ((head, False), ("0" * 40, True)):
                    Path(csv_path).write_text(clean.replace(
                        f"invargent: {head}\n", f"invargent: {revision}{evaluate.UNVERIFIED_REV}\n"),
                        encoding="utf-8")
                    with self.subTest(unverified=revision), (
                            self.assertRaisesRegex(SystemExit, "compiler revision mismatch")
                            if refused else contextlib.nullcontext()):
                        evaluate.verify_ablation_inputs(csv_path, by_name)
                Path(csv_path).write_text(clean, encoding="utf-8")

                # An unrelated file in the same custom directory must still fail.
                unrelated = write_file("bench/run-a/unrelated.py", "x = 1\n")
                try:
                    with self.assertRaises(SystemExit) as caught:
                        evaluate.verify_ablation_inputs(csv_path, by_name)
                    self.assertIn("compiler revision mismatch", str(caught.exception))
                finally:
                    os.remove(unrelated)

                # Outside a checkout, equal `unknown` revisions prove nothing.
                recorded = read_text(csv_path)
                with open(csv_path, "w", encoding="utf-8", newline="") as f:
                    f.write(recorded.replace(f"invargent: {head}", "invargent: unknown"))
                with mock.patch.object(evaluate, "ROOT", os.path.join(repo, "bench")), \
                     self.assertRaises(SystemExit) as caught:
                    evaluate.verify_ablation_inputs(csv_path, by_name)
                self.assertIn("compiler revision unknown", str(caught.exception))

    def test_floor_division_and_parity_tally_exclude_own_outputs(self):
        demo_src = (
            'external let div2 : ∀n. Integer (2 n) → Integer n = "fun x -> x / 2"\n'
            'let half x = div2 x\n'
        )
        tracked_floor = "(* tracked floor variant *)\n"
        initial = {
            "src/Main.ml": "()\n",
            "bench/evaluate.py": "# harness\n",
            "bench/floor/demo.universal.gadt": tracked_floor,
            "examples/demo.gadt": demo_src,
        }
        with self._temp_git_repo(initial, prefix="invargent-writers-out-") as (
            repo, head, _git, write_file
        ):
            dirty = f"{head} (uncommitted changes)"
            fake_exe = os.path.join(repo, "_build", "invargent")
            os.makedirs(os.path.dirname(fake_exe), exist_ok=True)
            with open(fake_exe, "wb") as f:
                f.write(b"#!/bin/sh\necho release\n")
            os.chmod(fake_exe, 0o755)
            examples_dir = os.path.join(repo, "examples")
            floor_dir = os.path.join(repo, "bench", "floor")

            # Consecutive floor_division.py --out --emit runs into bench/run-floor
            # emit both variants and stay clean; an unrelated file marks dirty.
            with self.subTest(writer="floor_division"):
                floor_out = os.path.join(repo, "bench", "run-floor")
                floor_csv = os.path.join(floor_out, "floor_division.csv")
                emitted_ex = os.path.join(floor_out, "demo.existential.gadt")
                emitted_univ = os.path.join(floor_out, "demo.universal.gadt")
                fake_floor_res = {
                    "outcome": "accepts",
                    "time": "0.01",
                    "annotations": 0,
                    "fixture_sha256": "0" * 64,
                    "signature": ["val half : Int"],
                    "message": "",
                }
                floor_argv = [
                    "floor_division.py", "--no-build",
                    "--out", floor_out, "--emit", floor_out, "demo",
                ]
                try:
                    with mock.patch.object(evaluate, "EXAMPLES", examples_dir), \
                         mock.patch.object(evaluate, "EXE", fake_exe), \
                         mock.patch.object(floor_division, "FLOOR", floor_dir), \
                         mock.patch.object(evaluate, "load_programs", return_value=[("demo", "dsolve", "", "", "")]), \
                         mock.patch.object(evaluate, "dsolve_table", return_value={"demo": {}}), \
                         mock.patch.object(floor_division, "run_one", return_value=fake_floor_res), \
                         mock.patch.object(floor_division.shutil, "which", return_value="/usr/bin/z3"), \
                         mock.patch.object(sys, "argv", floor_argv), \
                         contextlib.redirect_stderr(io.StringIO()):
                        floor_division.main()
                        self.assertTrue(os.path.exists(emitted_ex))
                        self.assertTrue(os.path.exists(emitted_univ))
                        header1, _, _ = evaluate.read_csv_with_header(floor_csv)
                        self.assertEqual(evaluate.parse_header_meta(header1)["invargent"], head + evaluate.UNVERIFIED_REV)

                        floor_division.main()
                        header2, _, _ = evaluate.read_csv_with_header(floor_csv)
                        self.assertEqual(evaluate.parse_header_meta(header2)["invargent"], head + evaluate.UNVERIFIED_REV)

                        unrelated = write_file("bench/run-floor/unrelated.py", "x = 1\n")
                        try:
                            floor_division.main()
                            header3, _, _ = evaluate.read_csv_with_header(floor_csv)
                            self.assertEqual(evaluate.parse_header_meta(header3)["invargent"], dirty + evaluate.UNVERIFIED_REV)
                        finally:
                            os.remove(unrelated)
                finally:
                    if os.path.exists(floor_out):
                        shutil.rmtree(floor_out)
                self.assertEqual(evaluate.invargent_rev(), head)

            # floor_division.py --emit must refuse corpus directories before writing.
            with self.subTest(writer="floor_division_emit_collision"):
                floor_out = os.path.join(repo, "bench", "run-floor-bad")
                tracked_path = os.path.join(floor_dir, "demo.universal.gadt")
                for bad_emit in (floor_dir, examples_dir):
                    err = io.StringIO()
                    with mock.patch.object(evaluate, "EXAMPLES", examples_dir), \
                         mock.patch.object(evaluate, "EXE", fake_exe), \
                         mock.patch.object(floor_division, "FLOOR", floor_dir), \
                         mock.patch.object(evaluate, "load_programs", return_value=[("demo", "dsolve", "", "", "")]), \
                         mock.patch.object(evaluate, "dsolve_table", return_value={"demo": {}}), \
                         mock.patch.object(evaluate, "toolchain", side_effect=AssertionError("must not compute header")), \
                         mock.patch.object(floor_division, "run_one", side_effect=AssertionError("must not run compiler")), \
                         mock.patch.object(sys, "argv", [
                             "floor_division.py", "--no-build",
                             "--out", floor_out, "--emit", bad_emit, "demo",
                         ]), \
                         contextlib.redirect_stderr(err):
                        with self.assertRaises(SystemExit) as caught:
                            floor_division.main()
                    self.assertNotEqual(caught.exception.code, 0)
                    self.assertIn("aliases input or protected directory", err.getvalue())
                    self.assertEqual(read_text(tracked_path), tracked_floor)
                    self.assertFalse(os.path.exists(os.path.join(examples_dir, "demo.existential.gadt")))

            # Consecutive parity_tally.py runs into bench/run-parity/parity.csv
            # stay clean; an unrelated file beside the CSV marks it dirty.
            with self.subTest(writer="parity_tally"):
                parity_out = os.path.join(repo, "bench", "run-parity", "parity.csv")
                fake_fixture = {
                    "program": "demo",
                    "scope": "bench",
                    "tier": "sprint",
                    "flags": "",
                    "target": "examples/demo.gadti.target",
                }
                fake_pair = {col: "" for col in parity_tally.CSV_COLUMNS}
                fake_pair.update({
                    "program": "demo",
                    "in_suite": "active",
                    "in_manifest": "1",
                    "outcome": "match_accept",
                    "old_outcome": "accepts",
                    "new_outcome": "accepts",
                    "fixture_sha256": "0" * 64,
                })
                try:
                    with mock.patch.object(evaluate, "EXAMPLES", examples_dir), \
                         mock.patch.object(evaluate, "DEV_EXE", fake_exe), \
                         mock.patch.object(parity_tally, "read_fixture_listing", return_value=([fake_fixture], "digest")), \
                         mock.patch.object(parity_tally, "run_fixture_pair", return_value=fake_pair), \
                         contextlib.redirect_stdout(io.StringIO()), \
                         contextlib.redirect_stderr(io.StringIO()):
                        rc1 = parity_tally.main(["--no-build", "--out", parity_out, "demo"])
                        self.assertEqual(rc1, 0)
                        header1, _, _ = evaluate.read_csv_with_header(parity_out)
                        self.assertEqual(evaluate.parse_header_meta(header1)["invargent"], head + evaluate.UNVERIFIED_REV)

                        rc2 = parity_tally.main(["--no-build", "--out", parity_out, "demo"])
                        self.assertEqual(rc2, 0)
                        header2, _, _ = evaluate.read_csv_with_header(parity_out)
                        self.assertEqual(evaluate.parse_header_meta(header2)["invargent"], head + evaluate.UNVERIFIED_REV)

                        unrelated = write_file("bench/run-parity/unrelated.py", "x = 1\n")
                        try:
                            rc3 = parity_tally.main(["--no-build", "--out", parity_out, "demo"])
                            self.assertEqual(rc3, 0)
                            header3, _, _ = evaluate.read_csv_with_header(parity_out)
                            self.assertEqual(evaluate.parse_header_meta(header3)["invargent"], dirty + evaluate.UNVERIFIED_REV)
                        finally:
                            os.remove(unrelated)
                finally:
                    parity_dir = os.path.dirname(parity_out)
                    if os.path.exists(parity_dir):
                        shutil.rmtree(parity_dir)
                self.assertEqual(evaluate.invargent_rev(), head)

    def test_parity_tally_refuses_out_aliasing_inputs(self):
        main_src = "let () = () (* compiler source *)\n"
        initial = {
            "src/Main.ml": main_src,
            "bench/evaluate.py": "# harness\n",
            "examples/demo.gadt": "let x = 1\n",
        }
        with self._temp_git_repo(initial, prefix="invargent-parity-alias-") as (
            repo, _head, _git, write_file
        ), tempfile.TemporaryDirectory(
            prefix="invargent-parity-ext-", dir=temp_parent()
        ) as outside:
            fake_exe = os.path.join(repo, "_build", "invargent")
            os.makedirs(os.path.dirname(fake_exe), exist_ok=True)
            with open(fake_exe, "wb") as f:
                f.write(b"#!/bin/sh\nexit 0\n")
            os.chmod(fake_exe, 0o755)
            examples_dir = os.path.join(repo, "examples")
            fake_fixture = {
                "program": "demo",
                "scope": "bench",
                "tier": "sprint",
                "flags": "",
                "target": "examples/demo.gadti.target",
            }

            edited_fixture = "let x = 2 (* local edit *)\n"
            demo_gadt = write_file("examples/demo.gadt", edited_fixture)
            counts_content = "old\tdemo\tInvarGenT:case\t40\t12\n"
            counts_path = write_file("bench/run-a/counts.tsv", counts_content)
            symlink_to_gadt = os.path.join(repo, "bench", "run-a", "demo-link.csv")
            os.symlink(demo_gadt, symlink_to_gadt)

            # Compiler-source collision vectors (all singly linked so no case
            # is masked by the st_nlink > 1 check):
            main_ml = os.path.join(repo, "src", "Main.ml")
            # 1. File symlink inside src/ pointing outside the tree, tested via
            #    the link, a two-hop link through bench/, AND the external target directly.
            ext_src_content = "let external_val = 42\n"
            ext_src = os.path.join(outside, "External.ml")
            with open(ext_src, "w", encoding="utf-8") as f:
                f.write(ext_src_content)
            linked_src = os.path.join(repo, "src", "Linked.ml")
            os.symlink(ext_src, linked_src)
            two_hop_src = os.path.join(repo, "bench", "run-a", "two-hop.csv")
            os.symlink(linked_src, two_hop_src)
            # 2. Directory symlink inside src/ pointing to a shared search dir,
            #    tested via both src/search/Search.ml and the external path directly.
            ext_search_dir = os.path.join(outside, "shared-search")
            os.makedirs(ext_search_dir)
            ext_search_content = "let search = 1\n"
            ext_search_ml = os.path.join(ext_search_dir, "Search.ml")
            with open(ext_search_ml, "w", encoding="utf-8") as f:
                f.write(ext_search_content)
            os.symlink(ext_search_dir, os.path.join(repo, "src", "search"))
            src_search_ml = os.path.join(repo, "src", "search", "Search.ml")
            # 3. Directory alias to src/ (and literal SRC/Main.ml on
            #    case-insensitive filesystems such as APFS).
            alias_src_dir = os.path.join(outside, "SRC")
            os.symlink(os.path.join(repo, "src"), alias_src_dir)
            alias_main = os.path.join(alias_src_dir, "Main.ml")

            singly_linked_cases = [
                ("tracked-fixture", ["--no-build", "--out", demo_gadt, "demo"], demo_gadt, edited_fixture),
                (
                    "suite-pass-counts",
                    ["--no-build", "--suite-pass-counts", counts_path, "--out", counts_path, "demo"],
                    counts_path,
                    counts_content,
                ),
                (
                    "symlink-to-fixture",
                    ["--no-build", "--out", symlink_to_gadt, "demo"],
                    demo_gadt,
                    edited_fixture,
                ),
                (
                    "symlinked-compiler-source-via-link",
                    ["--no-build", "--out", linked_src, "demo"],
                    ext_src,
                    ext_src_content,
                ),
                (
                    "symlinked-compiler-source-via-target",
                    ["--no-build", "--out", ext_src, "demo"],
                    ext_src,
                    ext_src_content,
                ),
                (
                    "two-hop-symlink-through-src",
                    ["--no-build", "--out", two_hop_src, "demo"],
                    ext_src,
                    ext_src_content,
                ),
                (
                    "symlinked-src-subdir-via-src",
                    ["--no-build", "--out", src_search_ml, "demo"],
                    ext_search_ml,
                    ext_search_content,
                ),
                (
                    "symlinked-src-subdir-via-target",
                    ["--no-build", "--out", ext_search_ml, "demo"],
                    ext_search_ml,
                    ext_search_content,
                ),
                (
                    "dir-alias-to-src",
                    ["--no-build", "--out", alias_main, "demo"],
                    main_ml,
                    main_src,
                ),
            ]
            upper_main = os.path.join(repo, "SRC", "Main.ml")
            if os.path.exists(upper_main):
                singly_linked_cases.append((
                    "case-insensitive-SRC-Main",
                    ["--no-build", "--out", upper_main, "demo"],
                    main_ml,
                    main_src,
                ))

            with mock.patch.object(evaluate, "EXAMPLES", examples_dir), \
                 mock.patch.object(evaluate, "DEV_EXE", fake_exe), \
                 mock.patch.object(parity_tally, "read_fixture_listing", return_value=([fake_fixture], "digest")), \
                 mock.patch.object(evaluate, "toolchain", side_effect=AssertionError("must not compute header")), \
                 mock.patch.object(parity_tally, "run_fixture_pair", side_effect=AssertionError("must not run compiler")):
                for label, argv, preserved_path, expected_content in singly_linked_cases:
                    with self.subTest(case=label):
                        self.assertEqual(os.lstat(preserved_path).st_nlink, 1)
                        err = io.StringIO()
                        with contextlib.redirect_stdout(io.StringIO()), \
                             contextlib.redirect_stderr(err):
                            rc = parity_tally.main(argv)
                        self.assertNotEqual(rc, 0)
                        self.assertIn("aliases tally input", err.getvalue())
                        self.assertNotIn("multiply linked file", err.getvalue())
                        self.assertEqual(read_text(preserved_path), expected_content)

                # Create each hard link only inside its own case so singly linked
                # controls above cannot be masked by st_nlink > 1.
                hardlink_cases = [
                    (
                        "hardlink-to-counts",
                        counts_path,
                        os.path.join(repo, "bench", "run-a", "counts-hardlink.csv"),
                        ["--no-build", "--suite-pass-counts", counts_path, "--out",
                         os.path.join(repo, "bench", "run-a", "counts-hardlink.csv"), "demo"],
                        counts_content,
                    ),
                    (
                        "hardlink-to-compiler-source",
                        main_ml,
                        os.path.join(repo, "bench", "parity-from-main.csv"),
                        ["--no-build", "--out",
                         os.path.join(repo, "bench", "parity-from-main.csv"), "demo"],
                        main_src,
                    ),
                ]
                for label, target_path, link_path, argv, expected_content in hardlink_cases:
                    with self.subTest(case=label):
                        os.link(target_path, link_path)
                        try:
                            err = io.StringIO()
                            with contextlib.redirect_stdout(io.StringIO()), \
                                 contextlib.redirect_stderr(err):
                                rc = parity_tally.main(argv)
                            self.assertNotEqual(rc, 0)
                            self.assertIn("multiply linked file", err.getvalue())
                            self.assertEqual(read_text(target_path), expected_content)
                        finally:
                            os.remove(link_path)

    def test_parity_tally_write_csv_follows_symlink_parent_traversal(self):
        initial = {
            "src/Main.ml": "let () = ()\n",
            "bench/evaluate.py": "# harness\n",
            "examples/demo.gadt": "let x = 1\n",
        }
        with self._temp_git_repo(initial, prefix="invargent-parity-symlink-") as (
            repo, head, _git, _write_file
        ), tempfile.TemporaryDirectory(
            prefix="invargent-parity-outside-", dir=temp_parent()
        ) as outside:
            sub = os.path.join(repo, "bench", "sub")
            os.makedirs(sub)
            link = os.path.join(outside, "link")
            os.symlink(sub, link)

            fake_pair = {col: "" for col in parity_tally.CSV_COLUMNS}
            fake_pair.update({
                "program": "demo",
                "in_suite": "active",
                "in_manifest": "1",
                "outcome": "accepts",
                "new_outcome": "accepts",
                "fixture_sha256": "0" * 64,
            })

            # Direct write_csv through symlink/.. creates the real target parent,
            # not a sibling directory beside the symlink.
            direct_out = os.path.join(link, "..", "run-a", "nested", "parity.csv")
            parity_tally.write_csv(direct_out, [fake_pair], ["scope: all"])
            real_direct = os.path.join(repo, "bench", "run-a", "nested", "parity.csv")
            self.assertTrue(os.path.isfile(real_direct))
            self.assertFalse(os.path.exists(os.path.join(outside, "run-a")))
            _, _, rows = evaluate.read_csv_with_header(real_direct)
            self.assertEqual([r["program"] for r in rows], ["demo"])
            shutil.rmtree(os.path.join(repo, "bench", "run-a"))

            # End-to-end parity_tally.main through symlink/.. writes to the real
            # checkout path and keeps invargent_rev clean via _repo_relpath().
            fake_exe = os.path.join(repo, "_build", "invargent")
            os.makedirs(os.path.dirname(fake_exe), exist_ok=True)
            with open(fake_exe, "wb") as f:
                f.write(b"#!/bin/sh\nexit 0\n")
            os.chmod(fake_exe, 0o755)
            fake_fixture = {
                "program": "demo",
                "scope": "bench",
                "tier": "sprint",
                "flags": "",
                "target": "examples/demo.gadti.target",
            }
            main_out = os.path.join(link, "..", "run-b", "parity.csv")
            with mock.patch.object(evaluate, "EXAMPLES", os.path.join(repo, "examples")), \
                 mock.patch.object(evaluate, "DEV_EXE", fake_exe), \
                 mock.patch.object(parity_tally, "read_fixture_listing", return_value=([fake_fixture], "digest")), \
                 mock.patch.object(parity_tally, "run_fixture_pair", return_value=fake_pair), \
                 contextlib.redirect_stdout(io.StringIO()), \
                 contextlib.redirect_stderr(io.StringIO()):
                rc = parity_tally.main(["--no-build", "--out", main_out, "demo"])
                self.assertEqual(rc, 0)
                real_main = os.path.join(repo, "bench", "run-b", "parity.csv")
                self.assertTrue(os.path.isfile(real_main))
                self.assertFalse(os.path.exists(os.path.join(outside, "run-b")))
                header, _, _ = evaluate.read_csv_with_header(real_main)
                self.assertEqual(evaluate.parse_header_meta(header)["invargent"], head + evaluate.UNVERIFIED_REV)

                # Run a second time while bench/run-b/parity.csv already exists so
                # invargent_rev() exercises _repo_relpath() exclusion through the symlink.
                rc2 = parity_tally.main(["--no-build", "--out", main_out, "demo"])
                self.assertEqual(rc2, 0)
                header2, _, _ = evaluate.read_csv_with_header(real_main)
                self.assertEqual(evaluate.parse_header_meta(header2)["invargent"], head + evaluate.UNVERIFIED_REV)


class TestSetupSh(unittest.TestCase):
    """Tests for bench/setup.sh using isolated stub tools on PATH."""

    HOST_UTILS = (
        "bash", "sh", "env", "uname", "grep", "head", "mktemp", "cut", "mkdir",
        "install", "rm", "dirname", "sed", "gunzip", "gzip", "tar", "bzip2",
        "unzip", "sha256sum", "shasum", "printf", "cat", "cp",
    )

    def _make_env(self, root, *, uname_pair=("Darwin", "arm64"),
                  prefix_on_path=False, stubs=None, copy_script=False):
        bin_dir = os.path.join(root, "bin")
        prefix_dir = os.path.join(root, "prefix")
        home_dir = os.path.join(root, "home")
        tmp_dir = os.path.join(root, "tmp")
        call_log = os.path.join(root, "calls.log")
        for d in (bin_dir, prefix_dir, home_dir, tmp_dir):
            os.makedirs(d, exist_ok=True)
        for util in self.HOST_UTILS:
            found = shutil.which(util)
            if found:
                os.symlink(found, os.path.join(bin_dir, util))
        # Override uname so tests are independent of the host platform.
        sysname, machine = uname_pair
        self._write_stub(
            bin_dir, "uname",
            '#!/usr/bin/env bash\n'
            'case "${1:-}" in\n'
            '  -s) printf "%s\\n" "$STUB_UNAME_S" ;;\n'
            '  -m) printf "%s\\n" "$STUB_UNAME_M" ;;\n'
            '  *) printf "%s\\n" "$STUB_UNAME_S" ;;\n'
            'esac\n',
        )
        # Stub curl so no test reaches the network.
        self._write_stub(
            bin_dir, "curl",
            '#!/usr/bin/env bash\n'
            'printf "curl %s\\n" "$*" >> "$STUB_LOG"\n'
            'exit 99\n',
        )
        for name, body in (stubs or {}).items():
            self._write_stub(bin_dir, name, body)
        script = SETUP_SH
        if copy_script:
            bench_copy = os.path.join(root, "bench")
            os.makedirs(os.path.join(bench_copy, "liquid"), exist_ok=True)
            script = os.path.join(bench_copy, "setup.sh")
            shutil.copy2(SETUP_SH, script)
        path_val = f"{prefix_dir}:{bin_dir}" if prefix_on_path else bin_dir
        env = {
            "PATH": path_val,
            "PREFIX": prefix_dir,
            "HOME": home_dir,
            "TMPDIR": tmp_dir,
            "STUB_LOG": call_log,
            "STUB_GHCUP_BIN": bin_dir,
            "STUB_UNAME_S": sysname,
            "STUB_UNAME_M": machine,
        }
        return script, env, prefix_dir, call_log

    @staticmethod
    def _write_stub(bin_dir, name, content):
        path = os.path.join(bin_dir, name)
        if os.path.lexists(path):
            os.unlink(path)
        with open(path, "w", encoding="utf-8") as f:
            f.write(content)
        os.chmod(path, 0o755)

    def _run_setup(self, script, env, *args):
        return subprocess.run(
            ["bash", script, *args],
            env=env, capture_output=True, text=True, timeout=30,
        )

    @staticmethod
    def _ghcup_stubs():
        return {
            "ghcup": (
                "#!/usr/bin/env bash\n"
                'printf "ghcup %s\\n" "$*" >> "$STUB_LOG"\n'
                'if [ "${1:-}" = whereis ]; then printf "%s\\n" "$STUB_GHCUP_BIN"; fi\n'
            ),
            "ghc-9.14.1": (
                "#!/usr/bin/env bash\n"
                "printf 'The Glorious Glasgow Haskell Compilation System, version 9.14.1\\n'\n"
            ),
            "cabal-3.16.1.0": (
                "#!/usr/bin/env bash\n"
                'printf "cabal %s\\n" "$*" >> "$STUB_LOG"\n'
                'if [ "${1:-}" = --version ]; then\n'
                "  printf 'cabal-install version 3.16.1.0\\n'\n"
                'elif [ "${1:-}" = build ]; then\n'
                "  printf 'LIQUID: SAFE\\n'\n"
                "fi\n"
            ),
        }

    def test_unknown_and_extra_arguments_refused(self):
        with tempfile.TemporaryDirectory(dir=temp_parent()) as td:
            stubs = {
                "z3": '#!/usr/bin/env bash\nprintf "z3\\n" >> "$STUB_LOG"\nprintf "Z3 version 5.4.1 - 64 bit\\n"\n',
                "eld": '#!/usr/bin/env bash\nprintf "eld\\n" >> "$STUB_LOG"\nprintf "Eldarica v2.3\\n"\n',
                "golem": '#!/usr/bin/env bash\nprintf "golem\\n" >> "$STUB_LOG"\nprintf "Golem 0.9.0\\n"\n',
                **self._ghcup_stubs(),
            }
            script, env, _, call_log = self._make_env(td, stubs=stubs)
            bad_invocations = [
                ("--bogus",),
                ("",),
                ("--z3",),
                ("--eldarica", "--golem"),
                ("--solvers", "extra"),
            ]
            for args in bad_invocations:
                with self.subTest(args=args):
                    proc = self._run_setup(script, env, *args)
                    self.assertEqual(proc.returncode, 1, proc.stdout + proc.stderr)
                    self.assertEqual(proc.stdout, "")
                    self.assertIn("setup:", proc.stderr)
                    self.assertFalse(os.path.exists(call_log))

    def test_eldarica_alone_runs_only_eldarica(self):
        with tempfile.TemporaryDirectory(dir=temp_parent()) as td:
            stubs = {
                "eld": "#!/usr/bin/env bash\nprintf 'Eldarica v2.3\\nUsage: eld\\n'\n",
            }
            script, env, prefix, call_log = self._make_env(
                td, uname_pair=("Darwin", "arm64"), stubs=stubs,
            )
            proc = self._run_setup(script, env, "--eldarica")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertIn("eldarica: Eldarica v2.3 at ", proc.stdout)
            self.assertIn(f"Add {prefix} to PATH for the solvers.", proc.stdout)
            self.assertNotIn("z3:", proc.stdout)
            self.assertNotIn("golem:", proc.stdout)
            self.assertNotIn("ghc:", proc.stdout)
            self.assertFalse(os.path.exists(call_log))

        # When PREFIX is on PATH, no PATH hint is emitted.
        with tempfile.TemporaryDirectory(dir=temp_parent()) as td:
            stubs = {"eld": "#!/usr/bin/env bash\nprintf 'Eldarica v2.3\\n'\n"}
            script, env, _, _ = self._make_env(
                td, uname_pair=("Darwin", "arm64"), prefix_on_path=True, stubs=stubs,
            )
            proc = self._run_setup(script, env, "--eldarica")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertNotIn("Add ", proc.stdout)

        # Missing eld on a supported platform fetches only Eldarica, without z3/golem/ghcup.
        with tempfile.TemporaryDirectory(dir=temp_parent()) as td:
            script, env, _, call_log = self._make_env(
                td, uname_pair=("Darwin", "arm64"),
            )
            proc = self._run_setup(script, env, "--eldarica")
            self.assertEqual(proc.returncode, 99, proc.stdout + proc.stderr)
            self.assertIn(
                "eldarica/releases/download/v2.3/eldarica-arm64-osx.gz",
                read_text(call_log),
            )

    def test_golem_alone_runs_only_golem(self):
        with tempfile.TemporaryDirectory(dir=temp_parent()) as td:
            stubs = {"golem": "#!/usr/bin/env bash\nprintf 'Golem 0.9.0\\n'\n"}
            script, env, prefix, call_log = self._make_env(
                td, uname_pair=("Darwin", "arm64"), stubs=stubs,
            )
            proc = self._run_setup(script, env, "--golem")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertIn("golem: Golem 0.9.0 at ", proc.stdout)
            self.assertIn(f"Add {prefix} to PATH for the solvers.", proc.stdout)
            self.assertNotIn("z3:", proc.stdout)
            self.assertNotIn("eldarica:", proc.stdout)
            self.assertNotIn("ghc:", proc.stdout)
            self.assertFalse(os.path.exists(call_log))

        # Missing golem on a supported platform fetches only Golem.
        with tempfile.TemporaryDirectory(dir=temp_parent()) as td:
            script, env, _, call_log = self._make_env(
                td, uname_pair=("Linux", "x86_64"),
            )
            proc = self._run_setup(script, env, "--golem")
            self.assertEqual(proc.returncode, 99, proc.stdout + proc.stderr)
            self.assertIn(
                "golem/releases/download/v0.9.0/golem-x64-linux.tar.bz2",
                read_text(call_log),
            )

    def test_lone_solver_unsupported_platform(self):
        # JVM Eldarica 2.3 on PATH on Linux arm64 passes --eldarica, including
        # when the JVM prints startup notices on stderr or GC logs on stdout
        # before the banner.
        for label, eld_stub in (
            ("plain", "#!/usr/bin/env bash\nprintf 'Eldarica v2.3\\n'\n"),
            (
                "stderr_notice",
                "#!/usr/bin/env bash\n"
                "printf 'Picked up JAVA_TOOL_OPTIONS: -Xmx2g\\n' >&2\n"
                "printf 'Eldarica v2.3\\n'\n",
            ),
            (
                "stdout_gc_prefix",
                "#!/usr/bin/env bash\n"
                "printf '[0.001s][info][gc] Using G1\\nEldarica v2.3\\n'\n",
            ),
        ):
            with self.subTest(case=label):
                with tempfile.TemporaryDirectory(dir=temp_parent()) as td:
                    script, env, _, call_log = self._make_env(
                        td, uname_pair=("Linux", "arm64"), stubs={"eld": eld_stub},
                    )
                    proc = self._run_setup(script, env, "--eldarica")
                    self.assertEqual(proc.returncode, 0, proc.stderr)
                    self.assertIn("eldarica: Eldarica v2.3 at ", proc.stdout)
                    self.assertFalse(os.path.exists(call_log))

        # Missing or wrong-version eld on Linux arm64 fails --eldarica with exit 1.
        for stubs in ({}, {"eld": "#!/usr/bin/env bash\nprintf 'Eldarica v2.2\\n'\n"}):
            with self.subTest(eld_present=bool(stubs)):
                with tempfile.TemporaryDirectory(dir=temp_parent()) as td:
                    script, env, _, _ = self._make_env(
                        td, uname_pair=("Linux", "arm64"), stubs=stubs,
                    )
                    proc = self._run_setup(script, env, "--eldarica")
                    self.assertEqual(proc.returncode, 1, proc.stdout + proc.stderr)
                    self.assertIn("no native build for Linux arm64", proc.stderr)
                    self.assertNotIn("Skipping", proc.stdout + proc.stderr)
                    self.assertNotIn("Add ", proc.stdout)

        # Golem 0.9.0 already on PATH on Linux arm64 passes --golem.
        with tempfile.TemporaryDirectory(dir=temp_parent()) as td:
            stubs = {"golem": "#!/usr/bin/env bash\nprintf 'Golem 0.9.0\\n'\n"}
            script, env, _, _ = self._make_env(
                td, uname_pair=("Linux", "arm64"), stubs=stubs,
            )
            proc = self._run_setup(script, env, "--golem")
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertIn("golem: Golem 0.9.0 at ", proc.stdout)

        # Missing or wrong-version Golem (including a prefix match) fails --golem.
        for version in (None, "Golem 0.8.0", "Golem 0.9.0-rc1"):
            with self.subTest(golem_version=version):
                with tempfile.TemporaryDirectory(dir=temp_parent()) as td:
                    stubs = (
                        {}
                        if version is None
                        else {"golem": f"#!/usr/bin/env bash\nprintf '{version}\\n'\n"}
                    )
                    script, env, _, _ = self._make_env(
                        td, uname_pair=("Linux", "arm64"), stubs=stubs,
                    )
                    proc = self._run_setup(script, env, "--golem")
                    self.assertEqual(proc.returncode, 1, proc.stdout + proc.stderr)
                    self.assertIn("no release build for Linux arm64", proc.stderr)
                    self.assertNotIn("Skipping", proc.stdout + proc.stderr)

    def test_existing_modes_preserved(self):
        # On Linux arm64 with only z3 present, multi-tool modes still skip eld/golem.
        with tempfile.TemporaryDirectory(dir=temp_parent()) as td:
            stubs = {
                "z3": "#!/usr/bin/env bash\nprintf 'Z3 version 5.4.1 - 64 bit\\n'\n",
                **self._ghcup_stubs(),
            }
            script, env, _, call_log = self._make_env(
                td, uname_pair=("Linux", "arm64"), stubs=stubs, copy_script=True,
            )
            proc_solvers = self._run_setup(script, env, "--solvers")
            self.assertEqual(proc_solvers.returncode, 0, proc_solvers.stderr)
            self.assertIn("z3: Z3 version 5.4.1", proc_solvers.stdout)
            self.assertIn("Skipping.", proc_solvers.stdout)
            self.assertFalse(os.path.exists(call_log))

            proc_default = self._run_setup(script, env)
            self.assertEqual(proc_default.returncode, 0, proc_default.stderr)
            self.assertIn("ghc: ", proc_default.stdout)
            self.assertIn("cabal: ", proc_default.stdout)
            calls_default = read_text(call_log)
            self.assertIn("ghcup install ghc 9.14.1", calls_default)
            self.assertNotIn("cabal build", calls_default)

            os.unlink(call_log)
            proc_liquid = self._run_setup(script, env, "--liquid")
            self.assertEqual(proc_liquid.returncode, 0, proc_liquid.stderr)
            self.assertIn("LIQUID: SAFE", proc_liquid.stdout)
            calls_liquid = read_text(call_log)
            self.assertIn("cabal update", calls_liquid)
            self.assertIn("cabal build", calls_liquid)

    _solver_curl_stub = (
        "#!/usr/bin/env bash\n"
        'printf "curl %s\\n" "$*" >> "$STUB_LOG"\n'
        'out=""\n'
        'while [ "$#" -gt 0 ]; do\n'
        '  if [ "$1" = -o ]; then out="$2"; shift 2; else shift; fi\n'
        'done\n'
        'cp "$STUB_ARCHIVE" "$out"\n'
    )
    _solver_sha_stub = (
        "#!/usr/bin/env bash\n"
        'printf "%s  %s\\n" "$STUB_SHA256" "$1"\n'
    )
    _solver_cases = (
        (
            "--eldarica",
            "eldarica",
            "eld",
            "8b2d01a7abe5aaa56bf07f3cf657634ca708314844cef2c8f8b92ac1b72ccb93",
            "Eldarica v2.3",
            "Eldarica v2.2",
            "gz",
        ),
        (
            "--golem",
            "golem",
            "golem",
            "a8b9df27a875e24aca8698bcf8a1fd3dbcaf1847d04ede70e1d33f8f02d70afc",
            "Golem 0.9.0",
            "Golem 0.8.0",
            "tar.bz2",
        ),
    )

    def test_post_install_verification_for_single_solvers(self):
        # Exercise the real unpack + install -m 755 + destination probe path
        # with local archive fixtures (no network access).
        for flag, _, binary, expected_sha, banner, _, fmt in self._solver_cases:
            # 1. Working installed binary passes the destination probe.
            with self.subTest(flag=flag, outcome="ok"):
                with tempfile.TemporaryDirectory(dir=temp_parent()) as td:
                    archive = os.path.join(td, f"payload.{fmt}")
                    self._write_solver_archive(
                        archive, fmt, binary,
                        f"#!/usr/bin/env bash\nprintf '{banner}\\n'\n".encode("utf-8"),
                    )
                    stubs = {"curl": self._solver_curl_stub, "sha256sum": self._solver_sha_stub}
                    script, env, prefix, _ = self._make_env(
                        td, uname_pair=("Darwin", "arm64"), stubs=stubs,
                    )
                    env["STUB_ARCHIVE"] = archive
                    env["STUB_SHA256"] = expected_sha
                    proc = self._run_setup(script, env, flag)
                    target = os.path.join(prefix, binary)
                    self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
                    self.assertIn(f"installed {banner} as {target}", proc.stdout)
                    self.assertTrue(os.path.isfile(target))

            # 2. Unrunnable binary at the destination (kernel refuses exec) fails.
            with self.subTest(flag=flag, outcome="unrunnable"):
                with tempfile.TemporaryDirectory(dir=temp_parent()) as td:
                    archive = os.path.join(td, f"payload.{fmt}")
                    self._write_solver_archive(
                        archive, fmt, binary,
                        b"#!/nonexistent/interpreter\n",
                    )
                    stubs = {"curl": self._solver_curl_stub, "sha256sum": self._solver_sha_stub}
                    script, env, prefix, _ = self._make_env(
                        td, uname_pair=("Darwin", "arm64"), stubs=stubs,
                    )
                    env["STUB_ARCHIVE"] = archive
                    env["STUB_SHA256"] = expected_sha
                    proc = self._run_setup(script, env, flag)
                    target = os.path.join(prefix, binary)
                    self.assertEqual(proc.returncode, 1, proc.stdout + proc.stderr)
                    self.assertIn(target, proc.stderr)
                    self.assertNotIn("installed ", proc.stdout)

            # 3. Pre-existing directory at destination fails without writing inside it.
            with self.subTest(flag=flag, outcome="destination_is_dir"):
                with tempfile.TemporaryDirectory(dir=temp_parent()) as td:
                    archive = os.path.join(td, f"payload.{fmt}")
                    self._write_solver_archive(
                        archive, fmt, binary,
                        f"#!/usr/bin/env bash\nprintf '{banner}\\n'\n".encode("utf-8"),
                    )
                    stubs = {"curl": self._solver_curl_stub, "sha256sum": self._solver_sha_stub}
                    script, env, prefix, _ = self._make_env(
                        td, uname_pair=("Darwin", "arm64"), stubs=stubs,
                    )
                    target = os.path.join(prefix, binary)
                    os.mkdir(target)
                    env["STUB_ARCHIVE"] = archive
                    env["STUB_SHA256"] = expected_sha
                    proc = self._run_setup(script, env, flag)
                    self.assertEqual(proc.returncode, 1, proc.stdout + proc.stderr)
                    self.assertIn(target, proc.stderr)
                    self.assertNotIn("installed ", proc.stdout)
                    self.assertFalse(os.path.exists(os.path.join(target, binary)))

    @unittest.skipUnless(shutil.which("unzip"), "unzip is required for z3 .zip fixture")
    def test_post_install_verification_for_z3_zip(self):
        # Linux x86_64 z3 .zip fixture covering unpack, directory guard, and z3_ok checks.
        curl_copy_stub = (
            "#!/usr/bin/env bash\n"
            'out=""\n'
            'while [ "$#" -gt 0 ]; do\n'
            '  if [ "$1" = -o ]; then out="$2"; shift 2; else shift; fi\n'
            'done\n'
            'cp "$STUB_ARCHIVE" "$out"\n'
        )
        sha_stub = (
            "#!/usr/bin/env bash\n"
            'printf "%s  %s\\n" "$STUB_SHA256" "$1"\n'
        )
        z3_dir = "z3-5.4.1-x64-glibc-2.39"
        z3_member = f"{z3_dir}/bin/z3"
        z3_sha = "b548bac48ef2452b4e09ea2945cf4b011d5f43fcf39e4799df268ee7e0769d85"
        z3_banner = "Z3 version 5.4.1 - 64 bit"
        eld_ok_stub = "#!/usr/bin/env bash\nprintf 'Eldarica v2.3\\n'\n"
        golem_ok_stub = "#!/usr/bin/env bash\nprintf 'Golem 0.9.0\\n'\n"

        def write_z3_zip(path, payload_bytes):
            with zipfile.ZipFile(path, "w") as zf:
                zi = zipfile.ZipInfo(z3_member)
                zi.external_attr = 0o100755 << 16
                zf.writestr(zi, payload_bytes)

        with self.subTest(flag="--solvers", binary="z3", outcome="ok"):
            with tempfile.TemporaryDirectory(dir=temp_parent()) as td:
                archive = os.path.join(td, f"{z3_dir}.zip")
                write_z3_zip(
                    archive,
                    f"#!/usr/bin/env bash\nprintf '{z3_banner}\\n'\n".encode("utf-8"),
                )
                stubs = {
                    "curl": curl_copy_stub,
                    "sha256sum": sha_stub,
                    "eld": eld_ok_stub,
                    "golem": golem_ok_stub,
                }
                script, env, prefix, _ = self._make_env(
                    td, uname_pair=("Linux", "x86_64"), stubs=stubs,
                )
                env["STUB_ARCHIVE"] = archive
                env["STUB_SHA256"] = z3_sha
                proc = self._run_setup(script, env, "--solvers")
                target = os.path.join(prefix, "z3")
                self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
                self.assertIn(f"z3: installed {z3_banner} as {target}", proc.stdout)
                self.assertTrue(os.path.isfile(target))

        with self.subTest(flag="--solvers", binary="z3", outcome="unrunnable"):
            with tempfile.TemporaryDirectory(dir=temp_parent()) as td:
                archive = os.path.join(td, f"{z3_dir}.zip")
                write_z3_zip(archive, b"#!/nonexistent/interpreter\n")
                stubs = {
                    "curl": curl_copy_stub,
                    "sha256sum": sha_stub,
                    "eld": eld_ok_stub,
                    "golem": golem_ok_stub,
                }
                script, env, prefix, _ = self._make_env(
                    td, uname_pair=("Linux", "x86_64"), stubs=stubs,
                )
                env["STUB_ARCHIVE"] = archive
                env["STUB_SHA256"] = z3_sha
                proc = self._run_setup(script, env, "--solvers")
                target = os.path.join(prefix, "z3")
                self.assertEqual(proc.returncode, 1, proc.stdout + proc.stderr)
                self.assertIn("does not run here", proc.stderr)
                self.assertNotIn("z3: installed ", proc.stdout)
                self.assertFalse(os.path.exists(target))

        with self.subTest(flag="--solvers", binary="z3", outcome="destination_is_dir"):
            with tempfile.TemporaryDirectory(dir=temp_parent()) as td:
                archive = os.path.join(td, f"{z3_dir}.zip")
                write_z3_zip(
                    archive,
                    f"#!/usr/bin/env bash\nprintf '{z3_banner}\\n'\n".encode("utf-8"),
                )
                stubs = {
                    "curl": curl_copy_stub,
                    "sha256sum": sha_stub,
                    "eld": eld_ok_stub,
                    "golem": golem_ok_stub,
                }
                script, env, prefix, _ = self._make_env(
                    td, uname_pair=("Linux", "x86_64"), stubs=stubs,
                )
                target = os.path.join(prefix, "z3")
                os.mkdir(target)
                env["STUB_ARCHIVE"] = archive
                env["STUB_SHA256"] = z3_sha
                proc = self._run_setup(script, env, "--solvers")
                self.assertEqual(proc.returncode, 1, proc.stdout + proc.stderr)
                self.assertIn(f"z3: {target} is a directory", proc.stderr)
                self.assertNotIn("z3: installed ", proc.stdout)
                self.assertFalse(os.path.exists(os.path.join(target, "z3")))

        with self.subTest(flag="--solvers", binary="z3", outcome="installed_fails_probe"):
            # Passes the pre-install probe in the unpack directory, then reports
            # a wrong version once installed at $PREFIX/z3 so setup.sh's
            # post-install destination z3_ok check is exercised directly.
            with tempfile.TemporaryDirectory(dir=temp_parent()) as td:
                archive = os.path.join(td, f"{z3_dir}.zip")
                write_z3_zip(
                    archive,
                    (
                        "#!/usr/bin/env bash\n"
                        'if [ "$0" = "$FAIL_AT_PATH" ]; then\n'
                        "  printf 'Z3 version 4.12.0 - 64 bit\\n'\n"
                        "else\n"
                        f"  printf '{z3_banner}\\n'\n"
                        "fi\n"
                    ).encode("utf-8"),
                )
                stubs = {
                    "curl": curl_copy_stub,
                    "sha256sum": sha_stub,
                    "eld": eld_ok_stub,
                    "golem": golem_ok_stub,
                }
                script, env, prefix, _ = self._make_env(
                    td, uname_pair=("Linux", "x86_64"), stubs=stubs,
                )
                target = os.path.join(prefix, "z3")
                env["STUB_ARCHIVE"] = archive
                env["STUB_SHA256"] = z3_sha
                env["FAIL_AT_PATH"] = target
                proc = self._run_setup(script, env, "--solvers")
                self.assertEqual(proc.returncode, 1, proc.stdout + proc.stderr)
                self.assertIn(f"z3: installed {target} does not run", proc.stderr)
                self.assertNotIn("z3: installed ", proc.stdout)

    @staticmethod
    def _write_solver_archive(path, fmt, member_name, payload_bytes):
        if fmt == "gz":
            with open(path, "wb") as f:
                f.write(gzip.compress(payload_bytes))
        else:
            with tarfile.open(path, "w:bz2") as tf:
                info = tarfile.TarInfo(name=member_name)
                info.size = len(payload_bytes)
                info.mode = 0o755
                tf.addfile(info, io.BytesIO(payload_bytes))

    def test_prefix_reused_without_redownload(self):
        for flag, label, binary, expected_sha, banner, old_banner, fmt in self._solver_cases:
            # 1. Second run before $PREFIX is on PATH reuses $PREFIX/<bin> and
            # does not invoke curl again.
            with self.subTest(flag=flag, case="second_run_no_redownload"):
                with tempfile.TemporaryDirectory(dir=temp_parent()) as td:
                    archive = os.path.join(td, f"payload.{fmt}")
                    self._write_solver_archive(
                        archive, fmt, binary,
                        f"#!/usr/bin/env bash\nprintf '{banner}\\n'\n".encode("utf-8"),
                    )
                    stubs = {"curl": self._solver_curl_stub, "sha256sum": self._solver_sha_stub}
                    script, env, prefix, call_log = self._make_env(
                        td, uname_pair=("Darwin", "arm64"), stubs=stubs,
                    )
                    env["STUB_ARCHIVE"] = archive
                    env["STUB_SHA256"] = expected_sha
                    target = os.path.join(prefix, binary)

                    first = self._run_setup(script, env, flag)
                    self.assertEqual(first.returncode, 0, first.stdout + first.stderr)
                    self.assertIn(f"{label}: installed {banner} as {target}", first.stdout)
                    self.assertEqual(len(read_text(call_log).splitlines()), 1)

                    os.unlink(call_log)
                    second = self._run_setup(script, env, flag)
                    self.assertEqual(second.returncode, 0, second.stdout + second.stderr)
                    self.assertIn(f"{label}: {banner} at {target}", second.stdout)
                    self.assertNotIn("installed ", second.stdout)
                    self.assertNotIn("comes first on PATH", second.stdout)
                    self.assertIn(f"Add {prefix} to PATH for the solvers.", second.stdout)
                    self.assertFalse(os.path.exists(call_log))

            # 2. Working binary in $PREFIX off PATH is also accepted on an
            # unsupported platform without failing or downloading.
            with self.subTest(flag=flag, case="unsupported_platform_uses_prefix"):
                with tempfile.TemporaryDirectory(dir=temp_parent()) as td:
                    script, env, prefix, call_log = self._make_env(
                        td, uname_pair=("Linux", "arm64"),
                    )
                    self._write_stub(
                        prefix, binary,
                        f"#!/usr/bin/env bash\nprintf '{banner}\\n'\n",
                    )
                    target = os.path.join(prefix, binary)
                    proc = self._run_setup(script, env, flag)
                    self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
                    self.assertIn(f"{label}: {banner} at {target}", proc.stdout)
                    self.assertNotIn("comes first on PATH", proc.stdout)
                    self.assertFalse(os.path.exists(call_log))

            # 3. Wrong-version binary in $PREFIX off PATH is not reused.
            with self.subTest(flag=flag, case="wrong_version_in_prefix_redownloads"):
                with tempfile.TemporaryDirectory(dir=temp_parent()) as td:
                    script, env, prefix, call_log = self._make_env(
                        td, uname_pair=("Darwin", "arm64"),
                    )
                    self._write_stub(
                        prefix, binary,
                        f"#!/usr/bin/env bash\nprintf '{old_banner}\\n'\n",
                    )
                    proc = self._run_setup(script, env, flag)
                    self.assertEqual(proc.returncode, 99, proc.stdout + proc.stderr)
                    self.assertTrue(os.path.exists(call_log))

    def test_path_shadowing_notice(self):
        for flag, label, binary, expected_sha, banner, old_banner, fmt in self._solver_cases:
            # 1. Older binary on PATH shadows a working $PREFIX/<bin>, both when
            # $PREFIX is absent from PATH and when $PREFIX trails on PATH.
            for path_mode in ("prefix_absent", "prefix_after"):
                with self.subTest(flag=flag, case=path_mode):
                    with tempfile.TemporaryDirectory(dir=temp_parent()) as td:
                        old_stub = f"#!/usr/bin/env bash\nprintf '{old_banner}\\n'\n"
                        script, env, prefix, call_log = self._make_env(
                            td, uname_pair=("Darwin", "arm64"), stubs={binary: old_stub},
                        )
                        bin_dir = os.path.join(td, "bin")
                        if path_mode == "prefix_after":
                            env["PATH"] = f"{bin_dir}:{prefix}"
                        self._write_stub(
                            prefix, binary,
                            f"#!/usr/bin/env bash\nprintf '{banner}\\n'\n",
                        )
                        proc = self._run_setup(script, env, flag)
                        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
                        self.assertIn(f"{label}: {banner} at {os.path.join(prefix, binary)}", proc.stdout)
                        self.assertIn(
                            f"{label}: {os.path.join(bin_dir, binary)} comes first on PATH; "
                            f"put {prefix} ahead of it.",
                            proc.stdout,
                        )
                        if path_mode == "prefix_absent":
                            self.assertIn(f"Add {prefix} to PATH for the solvers.", proc.stdout)
                        else:
                            self.assertNotIn("Add ", proc.stdout)
                        self.assertFalse(os.path.exists(call_log))

            # 2. Fresh install into $PREFIX warns when an older PATH binary still
            # precedes $PREFIX, and stays quiet when $PREFIX already comes first.
            for prefix_first in (False, True):
                with self.subTest(flag=flag, case=f"fresh_install_prefix_first_{prefix_first}"):
                    with tempfile.TemporaryDirectory(dir=temp_parent()) as td:
                        archive = os.path.join(td, f"payload.{fmt}")
                        self._write_solver_archive(
                            archive, fmt, binary,
                            f"#!/usr/bin/env bash\nprintf '{banner}\\n'\n".encode("utf-8"),
                        )
                        stubs = {
                            binary: f"#!/usr/bin/env bash\nprintf '{old_banner}\\n'\n",
                            "curl": self._solver_curl_stub,
                            "sha256sum": self._solver_sha_stub,
                        }
                        script, env, prefix, _ = self._make_env(
                            td, uname_pair=("Darwin", "arm64"),
                            prefix_on_path=prefix_first, stubs=stubs,
                        )
                        bin_dir = os.path.join(td, "bin")
                        env["STUB_ARCHIVE"] = archive
                        env["STUB_SHA256"] = expected_sha
                        proc = self._run_setup(script, env, flag)
                        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
                        self.assertIn(
                            f"{label}: installed {banner} as {os.path.join(prefix, binary)}",
                            proc.stdout,
                        )
                        notice = (
                            f"{label}: {os.path.join(bin_dir, binary)} comes first on PATH; "
                            f"put {prefix} ahead of it."
                        )
                        if prefix_first:
                            self.assertNotIn("comes first on PATH", proc.stdout)
                        else:
                            self.assertIn(notice, proc.stdout)

            # 3. Working binary on PATH does not warn even when $PREFIX also has one.
            with self.subTest(flag=flag, case="working_path_no_warning"):
                with tempfile.TemporaryDirectory(dir=temp_parent()) as td:
                    ok_stub = f"#!/usr/bin/env bash\nprintf '{banner}\\n'\n"
                    script, env, prefix, call_log = self._make_env(
                        td, uname_pair=("Darwin", "arm64"), stubs={binary: ok_stub},
                    )
                    self._write_stub(prefix, binary, ok_stub)
                    bin_dir = os.path.join(td, "bin")
                    proc = self._run_setup(script, env, flag)
                    self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
                    self.assertIn(f"{label}: {banner} at {os.path.join(bin_dir, binary)}", proc.stdout)
                    self.assertNotIn("comes first on PATH", proc.stdout)
                    self.assertFalse(os.path.exists(call_log))

        # 4. --solvers emits the same shadowing notice across z3, Eldarica, and Golem.
        with self.subTest(case="solvers_all_three_shadowed"):
            with tempfile.TemporaryDirectory(dir=temp_parent()) as td:
                stubs = {
                    "z3": "#!/usr/bin/env bash\nprintf 'Z3 version 4.13.0 - 64 bit\\n'\n",
                    "eld": "#!/usr/bin/env bash\nprintf 'Eldarica v2.2\\n'\n",
                    "golem": "#!/usr/bin/env bash\nprintf 'Golem 0.8.0\\n'\n",
                }
                script, env, prefix, call_log = self._make_env(
                    td, uname_pair=("Darwin", "arm64"), stubs=stubs,
                )
                bin_dir = os.path.join(td, "bin")
                self._write_stub(prefix, "z3", "#!/usr/bin/env bash\nprintf 'Z3 version 5.4.1 - 64 bit\\n'\n")
                self._write_stub(prefix, "eld", "#!/usr/bin/env bash\nprintf 'Eldarica v2.3\\n'\n")
                self._write_stub(prefix, "golem", "#!/usr/bin/env bash\nprintf 'Golem 0.9.0\\n'\n")
                proc = self._run_setup(script, env, "--solvers")
                self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
                for label, binary in (("z3", "z3"), ("eldarica", "eld"), ("golem", "golem")):
                    self.assertIn(
                        f"{label}: {os.path.join(bin_dir, binary)} comes first on PATH; "
                        f"put {prefix} ahead of it.",
                        proc.stdout,
                    )
                self.assertFalse(os.path.exists(call_log))

        # 5. Invoking setup.sh with `bash +h` (hashing disabled) still succeeds
        # and emits the shadowing notice without aborting on `hash -r`.
        with self.subTest(case="bash_plus_h_shadowing"):
            with tempfile.TemporaryDirectory(dir=temp_parent()) as td:
                script, env, prefix, call_log = self._make_env(
                    td,
                    uname_pair=("Darwin", "arm64"),
                    stubs={"eld": "#!/usr/bin/env bash\nprintf 'Eldarica v2.2\\n'\n"},
                )
                bin_dir = os.path.join(td, "bin")
                self._write_stub(
                    prefix, "eld", "#!/usr/bin/env bash\nprintf 'Eldarica v2.3\\n'\n",
                )
                proc = subprocess.run(
                    ["bash", "+h", script, "--eldarica"],
                    env=env, capture_output=True, text=True, timeout=30,
                )
                self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
                self.assertIn(
                    f"eldarica: {os.path.join(bin_dir, 'eld')} comes first on PATH; "
                    f"put {prefix} ahead of it.",
                    proc.stdout,
                )
                self.assertFalse(os.path.exists(call_log))


if __name__ == "__main__":
    unittest.main(verbosity=2)

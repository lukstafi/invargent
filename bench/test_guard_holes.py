"""End-to-end guard probes and controls for the corpus tally.

Usage: python3 -B bench/test_guard_holes.py [--probe-bin PATH] [unittest arguments...]. The option
names GuardProbe.exe; without it the suite runs the binary under _build.
"""

import contextlib
import io
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import guard_holes as gh
from suite_options import run_suite, take_binaries, write_wrapper


ROW = ["example", "sprint", "", "", ""]
MAXIMUM = """let maximum : ∀m, n, k [k=max (m, n)]. Integer m → Integer n → Integer k =
  fun a b -> if(b) ≤ (a)then a else b
""".encode()
HEADER = "program\tstart\tend\tkind\toutcome\tedit\tunavailable_reason\n"
BASELINE = "example\t\t\tbaseline\taccepted\t\t\n"
SITE = "example\t1\t4\tif\taccepted\tb <= a\t\n"
SUMMARY = "# eligible=1 offered=1 accepted=1 index_only=0 undecided=0\n"

# GuardProbe honours an option that the inference, the checker or the hole
# report reads. It refuses one that only the compiler's driver reads, since the
# probe bypasses the driver, and one that prints to standard output.
HONOURED = frozenset("""
    -full_annot -not_annotating_fun -annotating_letin -show_extypes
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
    -check_solver -check_log -check_rlimit -check_timeout
    -reached -reducer_counts -trace -trace_answers
""".split())
REFUSED = frozenset("""
    -auto -auto_timeout -verify -update -holes_json -no_check
    -no_sig -no_ml -overwrite_ml -ml_file -ml_texts -no_verif -let_in_fallback
    -horn -horn_entry -horn_int -horn_check_answer -horn_model
    -inform -time -check_verbose -list_strategies -build_profile
    -no_source_options
""".split())


def compare(before, after, *options):
    with tempfile.TemporaryDirectory() as directory:
        base, head = (Path(directory, name) for name in ("base.tsv", "head.tsv"))
        base.write_text(before, encoding="utf-8")
        head.write_text(after, encoding="utf-8")
        return subprocess.run(
            [sys.executable, "-B", gh.__file__, "--compare", base, head, *options],
            capture_output=True, text=True, timeout=15,
        )


class GuardReportComparison(unittest.TestCase):
    def test_equal_reports_with_wrappers_and_reordered_rows(self):
        other = 'example\t5\t8\twhen\tunavailable\t\t"unknown prerequisite"\n'
        before = "EXECUTION SLOT macbook-pro: acquired\n" + HEADER + BASELINE + SITE + other
        after = HEADER + BASELINE + other.replace("prerequisite", "cause") + SITE
        after += "# sites {}\nEXECUTION LEG minix-amd-linux: done\nexit=0\n"
        proc = compare(before.replace("\n", "\r\n"), after)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("No baseline, edit or outcome differences.", proc.stdout)

    def test_identical_excerpts_need_a_summary_only_in_strict_mode(self):
        excerpt = HEADER + BASELINE + SITE
        proc = compare(excerpt, excerpt)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        proc = compare(excerpt, excerpt, "--strict")
        self.assertEqual(proc.returncode, 2, proc.stderr)
        self.assertIn("base.tsv: missing complete # eligible summary line", proc.stderr)
        self.assertEqual(proc.stdout, "")

    def test_strict_requires_the_whole_summary_in_each_footer(self):
        excerpt = HEADER + BASELINE + SITE
        for partial in (SUMMARY + excerpt, excerpt + "# sites {}\nexit=0\n",
                        excerpt + "# eligible=1\n", excerpt + SUMMARY.rstrip("\n")):
            with self.subTest(partial=partial):
                proc = compare(excerpt + SUMMARY, partial, "--strict")
                self.assertEqual(proc.returncode, 2, proc.stderr)
                self.assertIn("head.tsv: missing complete # eligible summary line", proc.stderr)
                self.assertEqual(proc.stdout, "")

    def test_strict_accepts_driver_output_and_checks_trailing_status(self):
        output = io.StringIO()
        result = ("accepted", [((1, 4, "if"), "accepted", "b <= a", None)])
        with patch.object(gh, "evaluate_fixture", return_value=result), contextlib.redirect_stdout(output):
            gh.run([ROW], jobs=1)
        report = output.getvalue()
        wrapped = report.replace("\n", "\r\n") + "EXECUTION LEG minix-amd-linux: done\n"
        proc = compare(report, wrapped + "exit=0\n", "--strict")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        proc = compare(report, report.replace("b <= a", "b < a"), "--strict")
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("edit changed", proc.stdout)
        proc = compare(report, wrapped + "exit=1\n", "--strict")
        self.assertEqual(proc.returncode, 2, proc.stderr)
        self.assertIn("failed guard report (exit=1)", proc.stderr)
        self.assertEqual(proc.stdout, "")

    def test_strict_requires_compare(self):
        with contextlib.redirect_stderr(io.StringIO()) as err, self.assertRaises(SystemExit) as exc:
            gh.main(["--strict"])
        self.assertEqual(exc.exception.code, 2)
        self.assertIn("--strict requires --compare", err.getvalue())

    def test_baseline_offer_and_outcome_changes(self):
        no_offer = "example\t5\t8\twhen\tindex_only\t\t\n"
        before = HEADER + BASELINE + SITE + no_offer + "other\t\t\tbaseline\taccepted\t\t\n"
        after = before.replace("other\t\t\tbaseline\taccepted", "other\t\t\tbaseline\trefuted")
        after = after.replace("accepted\tb <= a", "refuted\tb < a")
        after = after.replace("index_only\t\t", "accepted\t0 <= b\t")
        proc = compare(before, after)
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("other baseline: baseline verdict changed ('accepted' -> 'refuted')",
                      proc.stdout)
        self.assertIn("example [1,4): outcome changed ('accepted' -> 'refuted')", proc.stdout)
        self.assertIn("example [1,4): edit changed ('b <= a' -> 'b < a')", proc.stdout)
        self.assertIn("example [5,8): edit changed ('' -> '0 <= b')", proc.stdout)

    def test_edit_only_change(self):
        before = HEADER + BASELINE + SITE
        proc = compare(before, before.replace("b <= a", "b < a"))
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertEqual(proc.stdout, "example [1,4): edit changed ('b <= a' -> 'b < a')\n")

    def test_outcome_only_regression(self):
        before = HEADER + BASELINE + SITE
        proc = compare(before, HEADER + BASELINE + SITE.replace("accepted", "refuted"))
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertEqual(proc.stdout, "example [1,4): outcome changed ('accepted' -> 'refuted')\n")

    def test_unpaired_sites(self):
        before = HEADER + BASELINE + SITE
        proc = compare(before, before.replace("\t1\t4\t", "\t2\t5\t"))
        self.assertEqual(proc.returncode, 1, proc.stderr)
        self.assertIn("Base only: example [1,4)", proc.stdout)
        self.assertIn("Head only: example [2,5)", proc.stdout)

    def test_failed_reports_do_not_agree(self):
        partial = HEADER + BASELINE + SITE + "exit=1\n"
        proc = compare(partial, partial)
        self.assertEqual(proc.returncode, 2, proc.stderr)
        self.assertIn("failed guard report (exit=1)", proc.stderr)
        self.assertEqual(proc.stdout, "")

    def test_invalid_reports(self):
        before = HEADER + BASELINE + SITE
        cases = (
            (before + SITE, "duplicate key for example [1,4)"),
            (before + BASELINE, "duplicate key for example baseline"),
            (before.replace("\tif\t", "\teif\t"), "kind mismatch"),
            (before.replace("\tif\t", "\telse\t"), "unknown guard kind"),
            (before.replace("\t1\t4\t", "\t4\t1\t"), "invalid guard byte range"),
            (before.replace("b <= a\t", "b <= a"), "expected 7 columns, got 6"),
            (before.replace("unavailable_reason", "reason"), "expected seven-column"),
            (BASELINE.replace("\t", " "), "missing guard report header"),
            (HEADER, "guard report has no rows"),
            (before + "# sites {}\n" + SITE, "unexpected content after guard report footer"),
        )
        for after, diagnostic in cases:
            with self.subTest(diagnostic=diagnostic):
                proc = compare(before, after)
                self.assertEqual(proc.returncode, 2, proc.stderr)
                self.assertIn(diagnostic, proc.stderr)
                self.assertEqual(proc.stdout, "")


class SplitReports(unittest.TestCase):
    OTHER = "other\t\t\tbaseline\taccepted\t\t\n"

    def compare(self, base, head, *options):
        """Compare two sides, each a list of report bodies."""
        with tempfile.TemporaryDirectory() as directory:
            sides = []
            for side, bodies in (("base", base), ("head", head)):
                sides.append([Path(directory, f"{side}-{i}.tsv") for i in range(len(bodies))])
                for path, body in zip(sides[-1], bodies):
                    path.write_text(HEADER + body, encoding="utf-8")
            return subprocess.run(
                [sys.executable, "-B", gh.__file__, *options, "--compare", *sides[0],
                 "--head", *sides[1]], capture_output=True, text=True, timeout=15)

    def test_sides_may_be_split_differently(self):
        whole, parts = [BASELINE + SITE + self.OTHER], [self.OTHER, BASELINE + SITE]
        for base, head in ((whole, parts), (parts, whole), (parts, parts[::-1])):
            proc = self.compare(base, head)
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            self.assertEqual(proc.stdout, "No baseline, edit or outcome differences.\n")

    def test_a_change_or_a_missing_part_is_a_difference(self):
        parts = [self.OTHER, BASELINE + SITE]
        for head, line in (
                ([self.OTHER, BASELINE + SITE.replace("b <= a", "b < a")],
                 "example [1,4): edit changed ('b <= a' -> 'b < a')\n"),
                (parts[1:], "Base only: other baseline\n")):
            proc = self.compare(parts, head)
            self.assertEqual((proc.returncode, proc.stdout), (1, line), proc.stderr)

    def test_overlapping_parts_are_refused(self):
        # The parts share a program but no row.
        proc = self.compare([BASELINE, SITE], [BASELINE + SITE])
        self.assertEqual((proc.returncode, proc.stdout), (2, ""))
        self.assertIn("base-1.tsv: example is also in ", proc.stderr)

    def test_repeated_options_add_parts(self):
        with tempfile.TemporaryDirectory() as directory:
            paths = [Path(directory, name) for name in ("b1", "h1", "b2", "h2")]
            for path, body in zip(paths, (BASELINE, BASELINE.replace("accepted", "refuted"),
                                          self.OTHER, self.OTHER)):
                path.write_text(HEADER + body, encoding="utf-8")
            b1, h1, b2, h2 = paths
            proc = subprocess.run(
                [sys.executable, "-B", gh.__file__, "--compare", b1, "--head", h1,
                 "--compare", b2, "--head", h2], capture_output=True, text=True, timeout=15)
        self.assertEqual((proc.returncode, proc.stdout), (
            1, "example baseline: baseline verdict changed ('accepted' -> 'refuted')\n"), proc.stderr)

    def test_strict_reads_every_part(self):
        whole = [BASELINE + SITE + self.OTHER + SUMMARY]
        for last, status in ((SUMMARY, 0), ("", 2)):
            proc = self.compare(whole, [self.OTHER + SUMMARY, BASELINE + SITE + last], "--strict")
            self.assertEqual(proc.returncode, status, proc.stderr)
        self.assertIn("head-1.tsv: missing complete # eligible summary line", proc.stderr)


class BuildLock(unittest.TestCase):
    """The driver's build beside another dune. The `dune` here is a script."""

    LOCKED = "echo 'Error: Another Dune instance is currently running. Aborting...' >&2; exit 1"

    def build(self, script, wait=60, **clock):
        """Run the driver on no program, with `script` as dune's, which finds a line
        for each of its runs in "$0.runs". Return the driver's exit status, its stderr
        and the number of runs."""
        with tempfile.TemporaryDirectory() as root:
            dune = Path(root, "dune")
            dune.write_text(f'#!/bin/sh\necho run >> "$0.runs"\n{script}\n', encoding="utf-8")
            dune.chmod(0o755)
            err = io.StringIO()
            with patch.dict(os.environ, {"PATH": f"{root}{os.pathsep}{os.environ['PATH']}"}), \
                 patch.object(gh, "BUILD_LOCK_WAIT", wait), \
                 patch.multiple(gh.ev, **(clock or {"DUNE_RETRY_SECONDS": 0.05})), \
                 patch.object(gh, "run", lambda *args, **kwargs: {}), \
                 contextlib.redirect_stderr(err):
                try:
                    status = gh.main([])
                except SystemExit as exc:
                    status = exc.code
            return status, err.getvalue(), len(Path(f"{dune}.runs").read_text(encoding="utf-8").splitlines())

    def test_waits_for_another_dune(self):
        status, err, runs = self.build(f'[ $(wc -l < "$0.runs") -ge 3 ] || {{ {self.LOCKED}; }}')
        self.assertEqual((status, runs), (0, 3), err)
        self.assertEqual(err, "Another dune holds the build lock; waiting up to 60 s\n")

    def test_the_wait_is_bounded(self):
        status, err, runs = self.build(self.LOCKED, wait=0.3)
        self.assertEqual(status, 2, err)
        self.assertGreater(runs, 1)
        self.assertIn("Error: Another Dune instance is currently running", err)

    def test_no_build_starts_after_the_deadline(self):
        # The lock is free at the third build, which would come at 4 s or, with a
        # shorter last pause, at the deadline of 3 s.
        now = [0]
        clock = SimpleNamespace(monotonic=lambda: now[0],
                                sleep=lambda seconds: now.append(now.pop() + seconds))
        status, err, runs = self.build(f'[ $(wc -l < "$0.runs") -ge 3 ] || {{ {self.LOCKED}; }}',
                                       wait=3, time=clock)
        self.assertEqual((status, runs, now), (2, 2, [3]), err)
        self.assertIn("Error: Another Dune instance is currently running", err)
        self.assertIn("returned non-zero exit status 1", err)

    def test_other_failures_are_not_repeated(self):
        status, err, runs = self.build("echo 'Error: Unbound value x' >&2; exit 1")
        self.assertEqual((status, runs), (2, 1), err)
        self.assertIn("Error: Unbound value x\n", err)


class CommittedBaseline(unittest.TestCase):
    """The baseline modes, on a two-program manifest in a scratch directory."""

    ANSWERS = {
        "alpha": ("accepted", [((1, 4, "if"), "accepted", "b <= a", None),
                               ((5, 8, "when"), "unavailable", None, "unknown | cause")]),
        "beta": ("accepted", [((2, 9, "eif"), "failed", None, None)]),
    }
    REVISION = "0123456789abcdef" * 2 + "01234567"

    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.answers = dict(self.ANSWERS)
        self.revision = self.REVISION
        for target, name, value in (
                (gh, "BASELINE", self.root / "guard_holes.tsv"),
                (gh, "README", self.root / "README.md"),
                (gh, "evaluate_fixture", lambda row, charges: self.answers[row[0]]),
                (gh.subprocess, "run",
                 lambda command, **kwargs: subprocess.CompletedProcess(command, 0, stderr=b"")),
                (gh.ev, "load_programs",
                 lambda: [[name, "sprint", "", "", ""] for name in self.answers]),
                (gh.ev, "invargent_rev", lambda: self.revision),
                (gh.ev, "first_line", lambda command: "Z3 version 0")):
            patcher = patch.object(target, name, value)
            patcher.start()
            self.addCleanup(patcher.stop)
        gh.README.write_text("before\n" + gh.TOTALS_BEGIN + gh.TOTALS_END + "after\n",
                             encoding="utf-8")

    def test_auto_row_runs_the_winning_settings(self):
        rows = []
        with patch.object(gh.ev, "load_programs", lambda: [["capped_pair", "sprint", "-auto", "", ""]]), \
             patch.object(gh, "evaluate_fixture",
                          lambda row, charges: rows.append(row) or self.answers["alpha"]):
            self.main()
        self.assertEqual([row[2] for row in rows], ["-iterations_timeout 24"])

    def main(self, *args):
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            try:
                status = gh.main(list(args))
            except SystemExit as exc:
                status = exc.code
        return status, out.getvalue(), err.getvalue()

    def record(self, *programs):
        _, report, _ = self.main(*programs)
        path = self.root / "run.tsv"
        path.write_text(report, encoding="utf-8")
        return self.main("--record", str(path))

    def capture(self):
        status, _, err = self.record()
        self.assertEqual(status, 0, err)

    def test_moved_outcome_edit_and_explanation(self):
        self.capture()
        status, out, _ = self.main("--baseline")
        self.assertEqual(status, 0)
        self.assertIn("# No baseline, edit, outcome or explanation differences.", out)
        for site, moved, line in (
                (1, ((5, 8, "when"), "failed", None, None),
                 "# alpha [5,8): outcome changed ('unavailable' -> 'failed')"),
                (1, ((5, 8, "when"), "unavailable", None, "another"),
                 "# alpha [5,8): explanation changed"),
                (0, ((1, 4, "if"), "accepted", "b < a", None),
                 "# alpha [1,4): edit changed ('b <= a' -> 'b < a')"),
                (0, ((1, 4, "eif"), "accepted", "b <= a", None),
                 "# alpha [1,4): kind changed ('if' -> 'eif')"),
                (0, ((0, 4, "if"), "accepted", "b <= a", None), "# Base only: alpha [1,4)")):
            with self.subTest(line=line):
                verdict, sites = self.ANSWERS["alpha"]
                self.answers["alpha"] = (verdict, [*sites[:site], moved, *sites[site + 1:]])
                status, out, _ = self.main("--baseline")
                self.assertEqual(status, 1)
                self.assertIn(line, out)
                self.assertEqual(self.main("--baseline", "beta")[0], 0)

    def test_whole_run_reports_manifest_changes(self):
        self.capture()
        self.answers["gamma"] = "inference_failed", []
        del self.answers["beta"]
        status, out, _ = self.main("--baseline")
        self.assertEqual(status, 1)
        self.assertIn("# Head only: gamma baseline", out)
        self.assertIn("# Base only: beta [2,9)", out)

    def test_slice_runs_its_programs_by_name(self):
        self.answers["aardvark"] = self.answers["beta"]
        for part, programs in (("1/2", ["aardvark", "beta"]), ("2/2", ["alpha"])):
            status, out, _ = self.main("--slice", part)
            self.assertEqual(status, 0)
            self.assertEqual([line.split("\t")[0] for line in out.splitlines()
                              if "\tbaseline\t" in line], programs)

    def test_slice_reports_manifest_changes(self):
        self.capture()
        for part in ("1/2", "2/2"):
            self.assertEqual(self.main("--baseline", "--slice", part)[0], 0)
        self.answers["gamma"] = "inference_failed", []
        del self.answers["beta"]
        reports = {part: self.main("--baseline", "--slice", part) for part in ("1/2", "2/2")}
        for part, joined in (("1/2", False), ("2/2", True)):
            status, out, _ = reports[part]
            self.assertEqual(status, 1)
            self.assertIn("# Base only: beta [2,9)", out)
            self.assertEqual("# Head only: gamma baseline" in out, joined)
            self.assertNotIn("only: alpha", out)
            path = self.root / "part.tsv"
            path.write_text(out, encoding="utf-8")
            self.assertEqual(self.main("--record", str(path))[0], 0)
        self.assertEqual(self.main("--baseline")[0], 0)

    def test_refused_selections(self):
        self.capture()
        for args, reason in (
                *((["--slice", part], "expected K/N with 1 <= K <= N")
                  for part in ("0/2", "3/2", "1", "1/2/3", "a/b")),
                (["--slice", "3/3"], "slice 3/3 selects no programs"),
                (["--slice", "1/2", "alpha"], "takes no programs"),
                (["--slice", "1/2", "--readme"], "no --slice"),
                (["--charges", "--readme"], "no --charges"),
                (["--compare", "a", "b", "c"], "--compare takes two reports"),
                (["--compare", "a"], "--compare takes two reports"),
                (["--baseline", "--head", "a"], "--head requires --compare")):
            with self.subTest(args=args):
                status, out, err = self.main(*args)
                self.assertEqual((status, out), (2, ""))
                self.assertIn(reason, err)

    def test_failed_run_is_not_a_difference(self):
        self.capture()
        with patch.object(gh, "evaluate_fixture", side_effect=RuntimeError("solver died")):
            status, _, err = self.main("--baseline")
        self.assertEqual(status, 2)
        self.assertIn("solver died", err)

    def test_record_changes_only_the_moved_rows(self):
        self.capture()
        before = gh.BASELINE.read_text(encoding="utf-8").splitlines()
        self.assertEqual(before[0], "# invargent: " + self.REVISION)
        self.answers["beta"] = "accepted", [((2, 9, "eif"), "index_only", None, None)]
        self.revision = "f" * 40
        moved = self.main("--baseline", "beta")[1]
        path = self.root / "moved.tsv"
        path.write_text(moved, encoding="utf-8")
        self.assertEqual(self.main("--record", str(path))[0], 0)
        after = gh.BASELINE.read_text(encoding="utf-8").splitlines()
        self.assertEqual(len(before), len(after))
        self.assertEqual([(a, b) for a, b in zip(before, after) if a != b],
                         [("beta\t2\t9\teif\tfailed\t\t", "beta\t2\t9\teif\tindex_only\t\t")])
        self.assertEqual(self.main("--baseline")[0], 0)
        readme = gh.README.read_text(encoding="utf-8")
        self.assertTrue(readme.startswith("before\n") and readme.endswith("after\n"))
        for line in ("Original programs: 2, of which 2 `accepted`.",
                     "| Eligible | 1 | 1 | 1 | 3 |", "| Edits offered | 1 | 0 | 0 | 1 |",
                     "| `index_only` | 0 | 1 | 0 | 1 |", "| `unknown \\| cause` | 0 | 0 | 1 | 1 |"):
            self.assertIn(line + "\n", readme)

    def test_record_drops_programs_that_left_the_manifest(self):
        self.capture()
        del self.answers["beta"]
        self.assertEqual(self.record("alpha")[0], 0)
        self.assertNotIn("beta", gh.BASELINE.read_text(encoding="utf-8"))

    def test_readme_follows_a_merged_baseline(self):
        self.capture()
        text = gh.BASELINE.read_text(encoding="utf-8")
        gh.BASELINE.write_text(text.replace("\tfailed\t", "\tindex_only\t"), encoding="utf-8")
        self.assertEqual(self.main("--readme")[0], 0)
        self.assertIn("| `index_only` | 0 | 1 | 0 | 1 |", gh.README.read_text(encoding="utf-8"))

    def test_timeout_keeps_its_own_row(self):
        self.answers["beta"] = "accepted", [((2, 9, "eif"), "timeout", None, None)]
        self.assertIn("undecided=1\n", self.main()[1])
        self.capture()
        readme = gh.README.read_text(encoding="utf-8")
        self.assertIn("| `timeout` | 0 | 1 | 0 | 1 |\n", readme)
        self.assertNotIn("`undecided`", readme)

    def test_refusals_write_nothing(self):
        self.assertEqual(self.record("alpha")[0], 2)
        self.revision += " (uncommitted changes)"
        self.assertIn("committed revision", self.record()[2])
        self.assertFalse(gh.BASELINE.exists())
        self.revision = self.REVISION
        self.capture()
        before = gh.BASELINE.read_bytes(), gh.README.read_bytes()
        excerpt = self.root / "excerpt.tsv"
        excerpt.write_text(HEADER + BASELINE.replace("example", "alpha"), encoding="utf-8")
        self.assertIn("missing complete", self.main("--record", str(excerpt))[2])
        excerpt.write_text(HEADER + BASELINE + SITE + SUMMARY, encoding="utf-8")
        self.assertIn("no manifest row for example", self.main("--record", str(excerpt))[2])
        self.assertEqual((gh.BASELINE.read_bytes(), gh.README.read_bytes()), before)
        text = before[0]
        gh.BASELINE.unlink()
        os.mkfifo(gh.BASELINE)
        excerpt.write_text(HEADER + BASELINE.replace("example", "alpha") + SUMMARY,
                           encoding="utf-8")
        # Opening the FIFO would block. The alarm turns that into a failure.
        def blocked(signum, frame):
            raise AssertionError("opened the FIFO")
        previous = signal.signal(signal.SIGALRM, blocked)
        self.addCleanup(signal.signal, signal.SIGALRM, previous)
        self.addCleanup(signal.alarm, 0)
        for mode in (["--readme"], ["--record", str(excerpt)]):
            signal.alarm(10)
            self.assertIn("not a regular file", self.main(*mode)[2])
        signal.alarm(0)
        gh.BASELINE.unlink()
        gh.BASELINE.write_bytes(text)
        real = gh.README.rename(self.root / "real.md")
        gh.README.symlink_to(real)
        self.assertIn("not a regular file", self.main("--readme")[2])
        self.assertEqual(real.read_bytes(), before[1])


class ManifestSlices(unittest.TestCase):
    def test_slices_cover_the_manifest_without_overlap(self):
        rows = gh.ev.load_programs()
        names = sorted(row[0] for row in rows)
        for n in (1, 2, 3, 12, len(rows)):
            with self.subTest(n=n):
                slices = [gh.slice_rows(rows, (k, n)) for k in range(1, n + 1)]
                self.assertEqual(sorted(row[0] for part in slices for row in part), names)
                self.assertEqual([gh.slice_rows(rows[::-1], (k, n)) for k in range(1, n + 1)],
                                 slices, "the order of the manifest's rows moved a slice")

    def test_shared_name_is_refused_in_every_slice(self):
        for part in ((1, 2), (2, 2)):
            with self.assertRaisesRegex(ValueError, "duplicate program name"):
                gh.slice_rows([ROW, ROW], part)


class CommittedTotals(unittest.TestCase):
    def test_baseline_covers_the_manifest(self):
        covered = {program for program, start, _ in gh.read_report(gh.BASELINE) if start is None}
        manifest = {row[0] for row in gh.ev.load_programs()}
        self.assertEqual(covered, manifest,
                         "run the new programs with bench/guard_holes.py and pass the report to "
                         "--record, which also drops programs that left the manifest")

    def test_readme_totals_agree_with_the_baseline(self):
        text = gh.BASELINE.read_text(encoding="utf-8")
        rows = gh.read_report(gh.BASELINE)
        self.assertEqual(gh.render_baseline(gh.provenance_lines(gh.BASELINE), rows), text,
                         "the baseline is not as --record writes it")
        readme = gh.README.read_text(encoding="utf-8")
        self.assertEqual(gh.update_readme(readme, text, rows), readme,
                         "run python3 -B bench/guard_holes.py --readme")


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
external let odd : ∀n. Integer n → Bool = "fun n -> n land 1 = 1"
let m = function x when odd x -> 1 | x when 0 <= x && odd (if x <= 1 then 2 else 3 - 1) -> 1 | _ -> 1
""".encode()
        sites = gh.probe("baseline", ROW, source)
        self.assertEqual([(kind, source[a:b]) for a, b, kind in sites], [
            ("if", b"(if a <= b then a else a) <= b"),
            ("if", b"a <= b"),
            ("eif", b"a <= b"),
            ("when", b"(0) <= x && x <= (5)"),
            ("when", b"0 <= 1"),
            # No report for a guard hole could restore a Boolean guard.
            ("if", b"x <= 1")])

    def test_written_maximum(self):
        site, = gh.probe("baseline", ROW, MAXIMUM)
        self.assertEqual(gh.evaluate_site(ROW, MAXIMUM, site), ("accepted", "b <= a", None))

    def test_sequenced_local_closure_recovery_and_refusal(self):
        hdr = 'external let need_pos : ∀k[1 ≤ k]. Integer k → () = "fun _ -> ()"\n'
        recovered = (hdr + """let f : ∀n. Integer n → Integer 0 = fun x ->
  ();
  let rec g : ∀k. Integer k → () = fun k ->
    if 1 <= k then need_pos k else () in
  g x; 0
""").encode()
        site, = gh.probe("baseline", ROW, recovered)
        self.assertEqual(gh.evaluate_site(ROW, recovered, site), ("accepted", "1 <= k", None))

        refused = (hdr + """let f : ∀n, a. Integer n → (() → a) → a = fun x k ->
  let g = fun () -> if 1 <= x then need_pos x else () in
  k (g ())
""").encode()
        refused_site, = gh.probe("baseline", ROW, refused)
        self.assertEqual(
            gh.evaluate_site(ROW, refused, refused_site),
            ("unavailable", None, "hole requirement depends on an invoked local closure"),
        )

    def test_edit_beside_the_claim_that_no_guard_is_needed(self):
        source = ("external need_pos : ∀k[1 ≤ k]. Integer k → ()\n"
                  "let f x = let rec g k = {} else () in ()\n")
        branch = "if 1 <= k then (let rec h j = need_pos j in h k)"
        clause = "match k with j when 1 <= j -> (let rec h i = need_pos i in h j) | _ -> ()"
        for text, edit in ((source.format(branch), "1 <= k"),
                           (source.replace("{} else ()", clause), "1 <= j")):
            text = text.encode()
            site, = gh.probe("baseline", ROW, text)
            hole, = gh.probe("report", ROW, text[:site[0]] + b" ? " + text[site[1]:])["holes"]
            self.assertEqual(hole["guard"]["status"], "no_guard_needed")
            self.assertEqual(gh.evaluate_site(ROW, text, site), ("accepted", edit, None))

    def test_written_avl_create_accessor(self):
        source = """datatype Avl : type * int
datacons Empty : ∀a. Avl (a, 0)
datacons Node :
  ∀a,k,m,n [k=max(m,n) ∧ 0≤m ∧ 0≤n ∧ n≤m+2 ∧ m≤n+2].
     Avl (a, m) * a * Avl (a, n) * Integer (k+1) ⟶ Avl (a, k+1)
let height = function
  | Empty -> 0
  | Node (_, _, _, k) -> k
let create :
   ∀k, n, a[k ≤ n + 2 ∧ 0 ≤ k ∧ n ≤ k + 2 ∧ 0 ≤ n].
   Avl (a, k) → a → Avl (a, n) → ∃i[i=max (k + 1, n + 1)].Avl (a, i) =
  fun l x r ->
  eif height l <= height r then Node (l, x, r, height r + 1)
  else Node (l, x, r, height l + 1)
""".encode()
        site, = gh.probe("baseline", ROW, source)
        self.assertEqual(gh.evaluate_site(ROW, source, site),
                         ("accepted", "height l <= height r", None))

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
        steps = [[0, 1, "if"], [1, 2, "when"], [2, 3, "eif"], [3, 4, "if"]]
        reports = [
            {"holes": [{"status": "unsolved" if reason is None else "unavailable",
                        "goal": reason,
                        "start": {"offset": a + 1}, "end": {"offset": a + 2}}]}
            for (a, _, _), reason in zip(steps, [*reasons, None])
        ]
        output = io.StringIO()
        with patch.object(gh, "probe", side_effect=[steps, *reports]), contextlib.redirect_stdout(output):
            with patch.object(Path, "read_bytes", return_value=b"abcd"):
                gh.run([ROW], jobs=1)
        *rows, _, _, tally, _ = output.getvalue().splitlines()[len(gh.PROVENANCE):]
        header, baseline, *sites = [row.split("\t") for row in rows]
        self.assertEqual(len(header), 7)
        self.assertEqual(header[-1], "unavailable_reason")
        self.assertEqual([len(row) for row in [baseline, *sites]], [len(header)] * 5)
        self.assertEqual(baseline[-2:], ["", ""])
        self.assertEqual([json.loads(site[-1]) for site in sites[:-1]], reasons)
        self.assertEqual(sites[-1][4:], ["unsolved", "", ""])
        prefix = "# unavailable reasons "
        self.assertTrue(tally.startswith(prefix))
        self.assertEqual(json.loads(tally[len(prefix):]),
                         {reasons[0]: 2, reasons[1]: 1})

    def test_unavailable_explanation_required(self):
        for reason in (None, ""):
            with self.subTest(reason=reason):
                report = {"holes": [{"status": "unavailable", "goal": reason,
                                     "start": {"offset": 1}, "end": {"offset": 2}}]}
                with patch.object(gh, "probe", return_value=report):
                    with self.assertRaisesRegex(ValueError, "missing unavailable explanation"):
                        gh.evaluate_site(ROW, b"a", [0, 1, "if"])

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

        def refute(mode, row, source, *tests):
            if mode == "check":
                checks.append(source)
                return "refuted"
            return original(mode, row, source, *tests)

        output = io.StringIO()
        with patch.object(gh, "probe", refute), contextlib.redirect_stdout(output):
            with patch.object(Path, "read_bytes", return_value=MAXIMUM):
                gh.run([ROW], jobs=1)
        self.assertEqual(checks, [MAXIMUM.replace("(b) ≤ (a)".encode(), b" b <= a ")])
        report = output.getvalue()
        proc = compare(report, report, "--strict")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        *rows, _, _, tally, summary = report.splitlines()[len(gh.PROVENANCE):]
        header, baseline, site = [row.split("\t") for row in rows]
        self.assertEqual(header[-1], "unavailable_reason")
        self.assertEqual(len(site), len(header))
        self.assertEqual(baseline[-2:], ["", ""])
        self.assertEqual(site[4:], ["refuted", "b <= a", ""])
        self.assertEqual(tally, "# unavailable reasons {}")
        self.assertIn("eligible=1 offered=1 accepted=0", summary)

    def test_charges_of_each_site(self):
        # An edit, two claims that no guard is needed, and a report with nothing to test.
        source = """external need_pos : ∀k[1 ≤ k]. Integer k → ()
external need_band : ∀k[0 ≤ k ∧ k ≤ 5]. Integer k → ()
let edit : ∀n. Integer n → () = fun x -> if 1 <= x then need_pos x else ()
let same : ∀n. Integer n → Integer n = fun x -> if 1 <= x then x else x
let plain = fun x y -> if x <= 0 then x else y
let band : ∀n. Integer n → () = fun x -> if 0 <= x && x <= 5 then need_band x else ()
""".encode()

        def report(*options):
            output = io.StringIO()
            with patch.object(gh.ev, "load_programs", return_value=[ROW]), \
                 patch.object(gh.ev, "dune_build"), \
                 patch.object(Path, "read_bytes", return_value=source), \
                 contextlib.redirect_stdout(output):
                self.assertEqual(gh.main([*options, ROW[0]]), 0)
            return output.getvalue().splitlines()

        plain, charged = report(), report("--charges")
        self.assertEqual([line for line in charged if not line.startswith("# charges ")], plain)
        starts = [line.split("\t")[1:3] for line in plain if "\tif\t" in line]
        lines = [line for line in charged if line.startswith("# charges ")]
        patterns = [
            r"# charges example \[%s,%s\) if accepted edit: ([1-9][0-9]*)/none" % tuple(starts[0]),
            r"# charges example \[%s,%s\) if no_guard_needed: ([0-9]+)/1000000" % tuple(starts[1]),
            r"# charges example \[%s,%s\) if no_guard_needed: ([0-9]+)/100000" % tuple(starts[2])]
        used = [re.fullmatch(pattern, line)[1] for pattern, line in zip(patterns, lines)]
        self.assertEqual(lines[3:], [
            *(f"# charges total: limit={limit} sites=1 tests=1 charges={n} largest={n}"
              for limit, n in (("none", used[0]), ("100000", used[2]), ("1000000", used[1]))),
            "# charges sites: tested=3 untested=1"])

    def test_charges_are_added_up_for_each_limit(self):
        report = {("p", 1, 4): ("if", "undecided", "", ""), ("p", 5, 8): ("when", "accepted", "a <= b", ""),
                  ("q", 1, 4): ("if", "index_only", "", "")}
        self.assertEqual(gh.charge_lines(report, {
            ("q", 1, 4): [], ("p", 5, 8): [(7, None)],
            ("p", 1, 4): [(3, None), (2, None), (0, 0), (90, 100)]}), [
            "# charges p [1,4) if undecided: 3/none, 2/none, 0/0, 90/100",
            "# charges p [5,8) when accepted edit: 7/none",
            "# charges total: limit=none sites=2 tests=3 charges=12 largest=7",
            "# charges total: limit=0 sites=1 tests=1 charges=0 largest=0",
            "# charges total: limit=100 sites=1 tests=1 charges=90 largest=90",
            "# charges sites: tested=2 untested=1"])

    def test_a_timeout_keeps_the_finished_tests(self):
        finished = b"TRACE item f guard_confirmation\nTRACE guard_confirmation charges=5 limit=none\n"
        for cut in (b"", b"TRACE guard_confirmation charges=7 lim", b"TRACE guard_confirmation charges=7 limit=10"):
            tests = []
            timeout = subprocess.TimeoutExpired("probe", 600, stderr=finished + cut)
            with self.subTest(cut=cut), patch.object(gh.subprocess, "run", side_effect=timeout):
                self.assertEqual(gh.probe("report", ROW, b"", tests), "timeout")
                self.assertEqual(tests, [(5, None)])

    def test_every_test_of_a_trace_is_read(self):
        # A branch's proposal is tested on its definition, then on each later one that uses it.
        self.assertEqual(gh.read_charges(
            b"TRACE guard_confirmation charges=6 limit=none\n"
            b"TRACE item g guard_confirmation\nTRACE pass=1 t=0.001s\n"
            b"TRACE guard_confirmation charges=40 limit=100\n"), [(6, None), (40, 100)])

    def test_an_unknown_charges_line_is_refused(self):
        with self.assertRaisesRegex(ValueError, "unexpected charges line"):
            gh.read_charges(b"TRACE guard_confirmation charges=5 limit=none t=0.1s\n")

    def test_every_compiler_option_is_honoured_or_refused(self):
        help_text = subprocess.run([gh.PROBE, "-help"], capture_output=True, text=True,
                                   encoding="utf-8", check=True, timeout=60).stdout
        docs = {}
        for line in help_text.splitlines()[1:]:
            option = re.match(r"  (-\S+) +(.*)", line)
            self.assertIsNotNone(option, f"not an option line: {line!r}")
            docs[option[1]] = option[2]
        for name in ("-help", "--help"):
            del docs[name]
        self.assertEqual(HONOURED & REFUSED, set())
        self.assertEqual(docs.keys(), HONOURED | REFUSED,
                         "add a new option to HONOURED (and to GuardProbe's list) or to REFUSED")
        refused = {name for name, doc in docs.items() if doc.startswith("Is not supported: ")}
        self.assertEqual(refused, REFUSED)

    def test_probe_refuses_options_it_would_ignore(self):
        for name in sorted(REFUSED):
            for mode in ("baseline", "report", "check", "mutations"):
                with self.subTest(name=name, mode=mode):
                    proc = subprocess.run([gh.PROBE, mode, "example", name], input=MAXIMUM,
                                          capture_output=True, timeout=60)
                    self.assertEqual((proc.returncode, proc.stdout), (2, b""))
                    self.assertIn(f": {name} is not supported: the probe".encode(), proc.stderr)

    def test_probe_refuses_options_stated_in_the_source(self):
        for mode in ("baseline", "report", "check", "mutations"):
            with self.subTest(mode=mode):
                proc = subprocess.run([gh.PROBE, mode, "example"],
                                      input=b"#options -prefer_guess\n" + MAXIMUM,
                                      capture_output=True, timeout=60)
                self.assertEqual((proc.returncode, proc.stdout), (2, b""))
                self.assertIn(b"the probe does not apply #options", proc.stderr)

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


class CommandLine(unittest.TestCase):
    PROBE_TEST = "GuardHoles.test_malformed_edits_fail_closed"

    def test_named_test_runs_a_probe_without_an_exe_suffix(self):
        with tempfile.TemporaryDirectory(prefix="it's ") as directory:
            probe = Path(directory, "probe")
            ran = write_wrapper(probe, gh.PROBE)
            proc = run_suite(__file__, "--probe-bin", str(probe), self.PROBE_TEST)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertIn("Ran 1 test ", proc.stderr)
            self.assertTrue(ran.exists(), "the suite ran another probe")

    def test_missing_probe_is_refused_before_any_test(self):
        with tempfile.TemporaryDirectory() as directory:
            missing = Path(directory, "probe")
            proc = run_suite(__file__, f"--probe-bin={missing}", self.PROBE_TEST)
        self.assertEqual(proc.returncode, 2, proc.stderr)
        self.assertIn(f"--probe-bin: not an executable file: {missing}", proc.stderr)
        self.assertNotIn("Ran ", proc.stderr)


if __name__ == "__main__":
    (probe_bin,), unittest_argv = take_binaries(sys.argv, "--probe-bin")
    gh.PROBE = probe_bin or gh.PROBE
    unittest.main(argv=unittest_argv)

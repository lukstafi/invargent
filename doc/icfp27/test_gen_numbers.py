#!/usr/bin/env python3
"""Regression tests for doc/icfp27/gen_numbers.py."""
import csv
import io
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

DOC_DIR = Path(__file__).absolute().parent
ROOT = DOC_DIR.parent.parent
GEN_NUMBERS_PY = DOC_DIR / "gen_numbers.py"


def _temp_parent():
    parent = os.environ.get("RUNNER_TEMP")
    return parent if parent and os.path.isdir(parent) else None


def _read_csv_header(csv_path):
    comments = []
    with open(csv_path, encoding="utf-8", newline="") as f:
        lines = iter(f)
        first = None
        for line in lines:
            if line.startswith("#"):
                comments.append(line)
            else:
                first = line
                break
        if first is None:
            return comments, []
        reader = csv.DictReader([first])
        return comments, list(reader.fieldnames or [])


def _run_gen_numbers_on_raw(tmp, raw_csv, *, out_name="out"):
    fake_root = Path(tmp) / "root"
    results_dir = fake_root / "bench" / "results"
    if not results_dir.is_dir():
        results_dir.mkdir(parents=True)
        for rel in (
            Path("bench") / "dsolve.tsv",
            Path("bench") / "liquidhaskell.tsv",
            Path("bench") / "results" / "toolchain.txt",
        ):
            shutil.copy(ROOT / rel, fake_root / rel)
    (results_dir / "results.csv").write_bytes(raw_csv)
    out_dir = Path(tmp) / out_name
    out_dir.mkdir(exist_ok=True)
    proc = subprocess.run(
        [sys.executable, "-B", str(GEN_NUMBERS_PY),
         "--root", str(fake_root), "--out", str(out_dir)],
        capture_output=True, text=True, timeout=60,
    )
    return proc, out_dir


class GenNumbersCliTest(unittest.TestCase):
    def test_reports_missing_solver_column_without_rows(self):
        # A header-only or empty table missing a required solver column gets
        # the regeneration message, not a crash on empty medians further on.
        comments, cols = _read_csv_header(ROOT / "bench" / "results" / "results.csv")
        with tempfile.TemporaryDirectory(
            prefix="invargent-gen-numbers-no-solver-", dir=_temp_parent()
        ) as tmp:
            for solver in ("spacer", "spacer_int", "eldarica"):
                with self.subTest(solver=solver):
                    dropped = {solver, solver + "_time", solver + "_model"}
                    fieldnames = [c for c in cols if c not in dropped]
                    buf = io.StringIO()
                    for line in comments:
                        buf.write(line)
                    csv.DictWriter(buf, fieldnames=fieldnames).writeheader()
                    proc, _ = _run_gen_numbers_on_raw(
                        tmp, buf.getvalue().encode("utf-8"), out_name="out-" + solver
                    )
                    self.assertNotEqual(proc.returncode, 0, solver)
                    self.assertIn("has no column for %s:" % solver, proc.stderr)
                    self.assertIn("rerun bench/evaluate.py", proc.stderr)
                    self.assertNotIn("Traceback", proc.stderr)
            with self.subTest(solver="empty"):
                proc, _ = _run_gen_numbers_on_raw(tmp, b"", out_name="out-empty")
                self.assertNotEqual(proc.returncode, 0)
                self.assertIn("has no column for spacer, spacer_int, eldarica:", proc.stderr)
                self.assertIn("rerun bench/evaluate.py", proc.stderr)
                self.assertNotIn("Traceback", proc.stderr)

    def test_reads_results_dir(self):
        # --results-dir replaces <root>/bench/results, which this root lacks;
        # the manifests still come from <root>/bench, and generated TeX matches
        # the committed files byte for byte.
        with tempfile.TemporaryDirectory(
            prefix="invargent-gen-numbers-results-dir-", dir=_temp_parent()
        ) as tmp:
            root = Path(tmp) / "root"
            results_dir = Path(tmp) / "elsewhere"
            (root / "bench").mkdir(parents=True)
            results_dir.mkdir()
            for name in ("dsolve.tsv", "liquidhaskell.tsv"):
                shutil.copy(ROOT / "bench" / name, root / "bench" / name)
            for name in ("results.csv", "toolchain.txt"):
                shutil.copy(ROOT / "bench" / "results" / name, results_dir / name)
            out_dir = Path(tmp) / "out"
            out_dir.mkdir()
            proc = subprocess.run(
                [sys.executable, "-B", str(GEN_NUMBERS_PY), "--root", str(root),
                 "--results-dir", str(results_dir), "--out", str(out_dir)],
                capture_output=True, text=True, timeout=60,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            for fn in ("numbers.tex", "tables.tex"):
                self.assertEqual(
                    (out_dir / fn).read_bytes(),
                    (DOC_DIR / fn).read_bytes(),
                    fn,
                )
            empty_out = Path(tmp) / "out-empty-results-dir"
            empty_out.mkdir()
            empty_proc = subprocess.run(
                [sys.executable, "-B", str(GEN_NUMBERS_PY), "--root", str(ROOT),
                 "--results-dir", "", "--out", str(empty_out)],
                capture_output=True, text=True, timeout=60,
            )
            self.assertNotEqual(empty_proc.returncode, 0)
            self.assertIn("--results-dir", empty_proc.stderr)
            self.assertEqual(list(empty_out.iterdir()), [])


if __name__ == "__main__":
    unittest.main()

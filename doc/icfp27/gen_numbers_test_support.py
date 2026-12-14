"""Run gen_numbers.py against the repository or a temporary results tree.

The subprocess check reads stderr lines that begin with CPython's unclosed-file
ResourceWarning. Callers assert on the exit code and any other diagnostics.
"""

from pathlib import Path
import shutil
import subprocess
import sys


DOC_DIR = Path(__file__).absolute().parent
ROOT = DOC_DIR.parent.parent
GEN_NUMBERS_PY = DOC_DIR / "gen_numbers.py"


def run_gen_numbers(args, *, script=GEN_NUMBERS_PY, cwd=None, env=None):
    proc = subprocess.run(
        [sys.executable, "-B", str(script), *args],
        cwd=cwd, env=env, capture_output=True, text=True, timeout=60,
    )
    for line in proc.stderr.splitlines():
        if line.startswith("ResourceWarning: unclosed file "):
            raise AssertionError(
                f"gen_numbers.py leaked an open file: {line}\n{proc.stderr}"
            )
    return proc


def run_gen_numbers_on_raw(tmp, raw_csv, *, out_name="out", script=GEN_NUMBERS_PY,
                          cwd=None, env=None):
    fake_root = Path(tmp) / "root"
    results_dir = fake_root / "bench" / "results"
    if not results_dir.is_dir():
        results_dir.mkdir(parents=True)
        for rel in ("bench/dsolve.tsv", "bench/liquidhaskell.tsv",
                    "bench/results/toolchain.txt",
                    "bench/results/entry_any.csv",
                    "bench/results/ablation.csv"):
            shutil.copy(ROOT / rel, fake_root / rel)
    (results_dir / "results.csv").write_bytes(raw_csv)
    out_dir = Path(tmp) / out_name
    out_dir.mkdir(exist_ok=True)
    proc = run_gen_numbers(
        ["--root", str(fake_root), "--out", str(out_dir)],
        script=script, cwd=cwd, env=env,
    )
    return proc, out_dir

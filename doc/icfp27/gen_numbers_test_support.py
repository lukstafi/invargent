"""Run gen_numbers.py against the repository or a temporary results tree.

The subprocess check reads stderr lines that begin with CPython's unclosed-file
ResourceWarning. Callers assert on the exit code and any other diagnostics.
"""

from pathlib import Path
import hashlib
import re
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


def create_floor_placeholders(root):
    # Only the names define the cohort. A reused test root would otherwise
    # need to overwrite the read-only copies from Dune's sandbox.
    for pattern in ("examples/*_exact.gadt", "bench/floor/*.gadt"):
        for src in ROOT.glob(pattern):
            dst = root / src.relative_to(ROOT)
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.touch()


def run_gen_numbers_on_results(
    tmp,
    *,
    results_bytes=None,
    floor_bytes=None,
    invariant_bytes=None,
    entry_any_bytes=None,
    ablation_bytes=None,
    toolchain_bytes=None,
    cross_host_bytes=None,
    drop_files=(),
    root_name="root",
    out_name="out",
    script=GEN_NUMBERS_PY,
    cwd=None,
    env=None,
):
    fake_root = Path(tmp) / root_name
    results_dir = fake_root / "bench" / "results"
    results_dir.mkdir(parents=True, exist_ok=True)
    create_floor_placeholders(fake_root)
    for rel in ("bench/dsolve.tsv", "bench/liquidhaskell.tsv", "bench/search_faults/manifest.tsv"):
        dst = fake_root / rel
        if not dst.exists():
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(ROOT / rel, dst)
    if not (results_dir / "mutation").exists():
        shutil.copytree(ROOT / "bench/results/mutation", results_dir / "mutation")
    if not (results_dir / "search_faults").exists():
        shutil.copytree(ROOT / "bench/results/search_faults", results_dir / "search_faults",
                        copy_function=shutil.copyfile)
    # Omit the committed cross-host summary when a test mutates one of the four
    # paired tables without supplying its own summary, so single-table tests do
    # not trip on the stale-summary refusal.
    tables_mutated = any(
        raw is not None and raw != (ROOT / "bench" / "results" / name).read_bytes()
        for name, raw in (
            ("results.csv", results_bytes),
            ("floor_division.csv", floor_bytes),
            ("entry_any.csv", entry_any_bytes),
            ("ablation.csv", ablation_bytes),
        )
    )
    effective_drop = set(drop_files)
    if tables_mutated and cross_host_bytes is None:
        effective_drop.add("cross_host.json")
    sources = {
        "results.csv": results_bytes,
        "floor_division.csv": floor_bytes,
        "invariant_retries.csv": invariant_bytes,
        "pre_witness.csv": None,
        "checker_solvers.csv": None,
        "entry_any.csv": entry_any_bytes,
        "ablation.csv": ablation_bytes,
        "cross_host.json": cross_host_bytes,
        "toolchain.txt": toolchain_bytes,
    }
    for name, raw in sources.items():
        dst = results_dir / name
        if name in effective_drop:
            if dst.exists() or dst.is_symlink():
                dst.unlink()
        elif raw is not None:
            dst.write_bytes(raw)
        elif not dst.exists():
            shutil.copy(ROOT / "bench" / "results" / name, dst)
    if ablation_bytes is not None:
        sf_ab = results_dir / "search_faults" / "ablation_other_type.csv"
        if sf_ab.exists():
            new_sha = hashlib.sha256(ablation_bytes).hexdigest()
            sf_ab.write_text(
                re.sub(
                    r"^# ablation_sha256: [0-9a-f]{64}$",
                    f"# ablation_sha256: {new_sha}",
                    sf_ab.read_text(encoding="utf-8"),
                    count=1,
                    flags=re.M,
                ),
                encoding="utf-8",
            )
    out_dir = Path(tmp) / out_name
    out_dir.mkdir(parents=True, exist_ok=True)
    proc = run_gen_numbers(
        ["--root", str(fake_root), "--out", str(out_dir)],
        script=script, cwd=cwd, env=env,
    )
    return proc, out_dir


def run_gen_numbers_on_raw(tmp, raw_csv, *, out_name="out", script=GEN_NUMBERS_PY,
                           cwd=None, env=None):
    return run_gen_numbers_on_results(
        tmp, results_bytes=raw_csv, out_name=out_name,
        script=script, cwd=cwd, env=env,
    )

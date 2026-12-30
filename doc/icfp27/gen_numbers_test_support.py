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
    quantified_bytes=None,
    default_bytes=None,
    times_bytes=None,
    witness_bytes=None,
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
    for rel in ("bench/dsolve.tsv", "bench/liquidhaskell.tsv"):
        dst = fake_root / rel
        if not dst.exists():
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(ROOT / rel, dst)
    if not (results_dir / "mutation").exists():
        shutil.copytree(ROOT / "bench/results/mutation", results_dir / "mutation")
    if not (results_dir / "search_faults").exists():
        shutil.copytree(ROOT / "bench/results/search_faults", results_dir / "search_faults",
                        copy_function=shutil.copyfile)
    # Omit the tables whose rows must match results.csv when a test mutates that file.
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
    if results_bytes not in (None, (ROOT / "bench" / "results" / "results.csv").read_bytes()):
        effective_drop |= {"quantified_queries.csv", "default_search.csv", "query_times.csv"}
    sources = {
        "results.csv": results_bytes,
        "floor_division.csv": floor_bytes,
        "invariant_retries.csv": invariant_bytes,
        "pre_witness.csv": None,
        "witness_queries.csv": witness_bytes,
        "quantified_queries.csv": quantified_bytes,
        "default_search.csv": default_bytes,
        "query_times.csv": times_bytes,
        "checker_solvers.csv": None,
        "round_trip.csv": None,
        "entry_any.csv": entry_any_bytes,
        "ablation.csv": ablation_bytes,
        "cross_host.json": cross_host_bytes,
        "toolchain.txt": toolchain_bytes,
    }
    ablation_mutated = (
        ablation_bytes is not None
        and ablation_bytes != (ROOT / "bench" / "results" / "ablation.csv").read_bytes()
    )
    if ablation_mutated:
        # Keep the committed search_faults/ paired with the committed ablation.csv
        # under fake_root and pass the mutated results via --results-dir without
        # search_faults/, matching gen_numbers.py's historical fallback.
        shutil.copyfile(ROOT / "bench" / "results" / "ablation.csv", results_dir / "ablation.csv")
        target_dir = Path(tmp) / f"{root_name}_results"
        target_dir.mkdir(parents=True, exist_ok=True)
        if not (target_dir / "mutation").exists():
            shutil.copytree(ROOT / "bench/results/mutation", target_dir / "mutation")
    else:
        target_dir = results_dir
    for name, raw in sources.items():
        dst = target_dir / name
        if name in effective_drop:
            if dst.exists() or dst.is_symlink():
                dst.unlink()
        elif raw is not None:
            dst.write_bytes(raw)
        elif not dst.exists():
            shutil.copy(ROOT / "bench" / "results" / name, dst)
    out_dir = Path(tmp) / out_name
    out_dir.mkdir(parents=True, exist_ok=True)
    cli_args = ["--root", str(fake_root), "--out", str(out_dir)]
    if ablation_mutated:
        cli_args.extend(["--results-dir", str(target_dir)])
    proc = run_gen_numbers(cli_args, script=script, cwd=cwd, env=env)
    return proc, out_dir


def run_gen_numbers_on_raw(tmp, raw_csv, *, out_name="out", script=GEN_NUMBERS_PY,
                           cwd=None, env=None):
    return run_gen_numbers_on_results(
        tmp, results_bytes=raw_csv, out_name=out_name,
        script=script, cwd=cwd, env=env,
    )

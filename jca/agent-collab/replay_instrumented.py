"""Repeatable recipe for the instrumented builds of thesis reviews 34, 35, 39, and 40.

Scope and boundaries:
- Reads only tracked git revisions and patch/driver/fixture files under this repository.
- Exports every historical revision via `git archive` into an isolated scratch
  directory outside the repository worktree (never mutating the worktree or
  reusing an existing output directory with pre-existing `.ml` or `.gadti` files).
- Applies each historical patch before the mechanical OCaml 5 compatibility
  rewrite (`ae3b6fd`), using strict zero-fuzz `git apply` (and optionally
  `patch -p1 --fuzz=0`), so an inapplicable patch fails loudly instead of
  masquerading as an instrumented build.
- Runs each historical driver with explicit per-command timeouts, stages the
  pre-#158 `.gadt` fixture snapshot (`d2300500`, `c1a1ce11~1`) separately from
  the current worktree's `Integer`-migrated fixtures, keeps a matching unmodified
  control for every instrumented build, and separates any comparison with the
  current compiler (`--current-compiler`) from the historical outcomes.
- Does not modify any historical review note, patch, or fixture in the worktree,
  and does not claim wall-clock timings on shared hosts as measurements.
"""

from __future__ import annotations

import argparse
import difflib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import time
from typing import Callable

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent

# Commit immediately preceding c1a1ce11 ("Audit numeric fixtures and exercise
# mixed checker obligations"), which migrated 9 of the 13 fixtures used by
# reviews 34, 35, 39, and 40 from Num/num syntax to Integer/int syntax.
PRE_MIGRATION_FIXTURE_REV = "d2300500e0213983826b42845f03810b338b23ea"

PINNED_REVISIONS = {
    "772b9b4": "772b9b45b31ac11ef2a0d8e88b391db21d55eaa5",
    "4fd76e5": "4fd76e542e5939dc97a47eac076770512bee49bf",
    "72c1ec3": "72c1ec3c584597a57e8d8b19332c70852d938088",
    "b56ec02": "b56ec02ed14e39d9292b282c7c8272e4a673acde",
    "e3b1348": "e3b1348603be70e8602d590e77381ae0c4e2dd16",
    "4785b90": "4785b90514da4eb5ffacaccdca9ae42e67240def",
    "a810765": "a810765ab5926b992aed9a79472c49457511455a",
    "ea0cf2c": "ea0cf2caf3914a052c502e2bc17809362b709135",
    "de5fd6a": "de5fd6adff6c5c3d1e102ea32e2c67bbd208084b",
    "f11480e": "f11480e42b4c64fd17f3b5f21d2e5d86f7e8f4f5",
}

PATCHES_22_26 = (
    "thesis-review-22-trace.patch",
    "thesis-review-23-interface.patch",
    "thesis-review-24-feedback.patch",
    "thesis-review-26-guard.patch",
)

ALL_PATCHES = (
    *PATCHES_22_26,
    "thesis-review-34-keys.patch",
    "thesis-review-35-admission.patch",
    "thesis-review-39-trace.patch",
    "thesis-review-40-rows.patch",
)

DRIVERS = {
    "34": "thesis-review-34.py",
    "35": "thesis-review-35.py",
    "39": "thesis-review-39.py",
    "40": "thesis-review-40.py",
}

OUTCOME_STATUSES = frozenset({
    "reproduced",
    "reproduced_with_offset",
    "changed_result",
    "inapplicable_patch",
    "build_failure",
    "timeout",
    "input_syntax_drift",
    "negative_control_passed",
    "negative_control_failed",
})

_OCAML5_TOKEN_RE = re.compile(
    r"\b(?:Pervasives\.|Array\.create\b|String\.capitalize\b|String\.uncapitalize\b|nonrec\b)"
)
_OCAML5_REPLACEMENTS = {
    "Pervasives.": "Stdlib.",
    "Array.create": "Array.make",
    "String.capitalize": "String.capitalize_ascii",
    "String.uncapitalize": "String.uncapitalize_ascii",
    "nonrec": "nonrecursive_branch",
}


def rewrite_ocaml5_compat(text: str) -> str:
    """Apply ae3b6fd's mechanical OCaml 5 compatibility edits outside literals and comments."""
    out: list[str] = []
    i = 0
    n = len(text)
    code_start = 0

    def flush(end: int) -> None:
        if end > code_start:
            out.append(
                _OCAML5_TOKEN_RE.sub(
                    lambda m: _OCAML5_REPLACEMENTS[m.group(0)],
                    text[code_start:end],
                )
            )

    while i < n:
        ch = text[i]
        if ch == "(" and i + 1 < n and text[i + 1] == "*":
            flush(i)
            start = i
            depth = 1
            i += 2
            while i < n and depth > 0:
                if text[i] == "(" and i + 1 < n and text[i + 1] == "*":
                    depth += 1
                    i += 2
                elif text[i] == "*" and i + 1 < n and text[i + 1] == ")":
                    depth -= 1
                    i += 2
                elif text[i] == '"':
                    i += 1
                    while i < n and text[i] != '"':
                        i += 2 if text[i] == "\\" else 1
                    i = min(i + 1, n)
                else:
                    i += 1
            out.append(text[start:i])
            code_start = i
        elif ch == '"':
            flush(i)
            start = i
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            i = min(i + 1, n)
            out.append(text[start:i])
            code_start = i
        elif ch == "'" and i + 1 < n:
            end_char = None
            if text[i + 1] == "\\":
                k = i + 2
                while k < n and k < i + 6 and text[k] != "'":
                    k += 1
                if k < n and text[k] == "'":
                    end_char = k + 1
            elif i + 2 < n and text[i + 2] == "'" and text[i + 1] != "\n":
                end_char = i + 3
            if end_char is not None:
                flush(i)
                out.append(text[i:end_char])
                i = end_char
                code_start = i
            else:
                i += 1
        else:
            i += 1
    flush(n)
    return "".join(out)


def apply_ocaml5_compat(src_dir: Path) -> int:
    """Rewrite all `.ml` and `.mli` files in `src_dir` for OCaml 5 compatibility."""
    changed = 0
    for path in sorted(src_dir.glob("*.ml")) + sorted(src_dir.glob("*.mli")):
        original = path.read_text(encoding="utf-8")
        updated = rewrite_ocaml5_compat(original)
        if updated != original:
            path.write_text(updated, encoding="utf-8")
            changed += 1
    return changed


def mutate_34_unchecked(checkout: Path) -> None:
    """Disable the final inferred-domain admission check (review 34 `--unchecked`)."""
    path = checkout / "src/Infer.ml"
    text = path.read_text(encoding="utf-8")
    target = "admits_key_query query sig_cn t scheme loc"
    if text.count(target) != 1:
        raise RuntimeError(f"Expected 1 occurrence of {target!r} in {path}, found {text.count(target)}")
    path.write_text(text.replace(target, "true", 1), encoding="utf-8")


def mutate_35_circular(checkout: Path) -> None:
    """Supply each pending probe with all other pending probes' facts (review 35 `--circular`)."""
    path = checkout / "src/Infer.ml"
    text = path.read_text(encoding="utf-8")
    target = (
        "       let rec certify facts keep pending =\n"
        "         let ready,rest = List.partition (fun (_,k,graph) ->\n"
        "             check ~vacuous:true k (graph @ facts)) pending in"
    )
    replacement = (
        "       let rec certify facts keep pending =\n"
        "         let ready,rest = List.partition (fun ((_,k,graph) as item) ->\n"
        "             let others = List.filter (fun other -> other != item) pending in\n"
        "             let extra = List.fold_left extend facts others in\n"
        "             check ~vacuous:true k (graph @ extra)) pending in"
    )
    if text.count(target) != 1:
        raise RuntimeError(f"Expected 1 occurrence of certify loop in {path}, found {text.count(target)}")
    path.write_text(text.replace(target, replacement, 1), encoding="utf-8")


def mutate_39_input(checkout: Path) -> None:
    """Quantify input slots too and omit `same_inputs` (review 39 `--input-mutant`)."""
    path = checkout / "src/Infer.ml"
    text = path.read_text(encoding="utf-8")
    target = (
        "      let post = eq observed value :: post and keys = vars_of_list output_slots in\n"
        "      let same_inputs = List.map2 (fun slot (_,term) -> eq (v slot) term) input_slots inputs in\n"
        "      let facts = original @ opened @ same_inputs in"
    )
    replacement = (
        "      let post = eq observed value :: post and keys = vars_of_list slots in\n"
        "      let facts = original @ opened in"
    )
    if text.count(target) != 1:
        raise RuntimeError(f"Expected 1 occurrence of same_inputs block in {path}, found {text.count(target)}")
    path.write_text(text.replace(target, replacement, 1), encoding="utf-8")


def mutate_39_witness(checkout: Path) -> None:
    """Omit projection of private package witnesses (review 39 `--witness-mutant`)."""
    path = checkout / "src/Infer.ml"
    text = path.read_text(encoding="utf-8")
    target = "NumS.common_result_possible ~keys ~witnesses ~admissions:cells ~post (inside @ facts)"
    replacement = "NumS.common_result_possible ~keys ~witnesses:VarSet.empty ~admissions:cells ~post (inside @ facts)"
    if text.count(target) != 1:
        raise RuntimeError(f"Expected 1 occurrence of common_result_possible call in {path}, found {text.count(target)}")
    path.write_text(text.replace(target, replacement, 1), encoding="utf-8")


MUTATIONS: dict[str, Callable[[Path], None]] = {
    "34_unchecked": mutate_34_unchecked,
    "35_circular": mutate_35_circular,
    "39_input": mutate_39_input,
    "39_witness": mutate_39_witness,
}

BUILD_SPECS: list[dict] = [
    {"name": "772b9b4-control", "rev": "772b9b4", "patches": (), "mutation": None, "numeric_driver": False},
    {"name": "4fd76e5-control", "rev": "4fd76e5", "patches": (), "mutation": None, "numeric_driver": False},
    {"name": "72c1ec3-control", "rev": "72c1ec3", "patches": (), "mutation": None, "numeric_driver": False},
    {"name": "b56ec02-control", "rev": "b56ec02", "patches": (), "mutation": None, "numeric_driver": False},
    {"name": "e3b1348-control", "rev": "e3b1348", "patches": (), "mutation": None, "numeric_driver": False},
    {"name": "4785b90-control", "rev": "4785b90", "patches": (), "mutation": None, "numeric_driver": False},
    {"name": "ea0cf2c-control", "rev": "ea0cf2c", "patches": (), "mutation": None, "numeric_driver": True},
    {"name": "de5fd6a-control", "rev": "de5fd6a", "patches": (), "mutation": None, "numeric_driver": False},
    {"name": "f11480e-control", "rev": "f11480e", "patches": (), "mutation": None, "numeric_driver": True},
    {"name": "72c1ec3-trace", "rev": "72c1ec3", "patches": (*PATCHES_22_26, "thesis-review-34-keys.patch"), "mutation": None, "numeric_driver": False},
    {"name": "b56ec02-trace", "rev": "b56ec02", "patches": (*PATCHES_22_26, "thesis-review-35-admission.patch"), "mutation": None, "numeric_driver": False},
    {"name": "ea0cf2c-trace", "rev": "ea0cf2c", "patches": ("thesis-review-22-trace.patch", "thesis-review-39-trace.patch"), "mutation": None, "numeric_driver": True},
    {"name": "ea0cf2c-rows", "rev": "ea0cf2c", "patches": ("thesis-review-40-rows.patch",), "mutation": None, "numeric_driver": False},
    {"name": "f11480e-trace", "rev": "f11480e", "patches": ("thesis-review-22-trace.patch", "thesis-review-39-trace.patch"), "mutation": None, "numeric_driver": True},
    {"name": "72c1ec3-unchecked", "rev": "72c1ec3", "patches": (), "mutation": "34_unchecked", "numeric_driver": False},
    {"name": "b56ec02-circular", "rev": "b56ec02", "patches": (), "mutation": "35_circular", "numeric_driver": False},
    {"name": "ea0cf2c-input-mutant", "rev": "ea0cf2c", "patches": (), "mutation": "39_input", "numeric_driver": False},
    {"name": "ea0cf2c-witness-mutant", "rev": "ea0cf2c", "patches": (), "mutation": "39_witness", "numeric_driver": False},
]


def assert_outside_repo(path: Path, repo_root: Path = REPO_ROOT) -> None:
    """Refuse work directories inside the repository worktree."""
    resolved = path.resolve()
    root = repo_root.resolve()
    if resolved == root or root in resolved.parents:
        raise ValueError(f"Work directory {resolved} must lie outside repository worktree {root}")


def assert_fresh_output_dir(directory: Path) -> None:
    """Refuse any output directory that already contains `.ml` or `.gadti` artifacts."""
    stale = sorted(p.name for p in directory.iterdir() if p.suffix in {".ml", ".gadti"})
    if stale:
        raise RuntimeError(f"Stale artifacts already present in {directory}: {', '.join(stale)}")


def verify_required_markers(output: str, required_patterns: tuple[str, ...]) -> list[str]:
    """Return any required regex pattern missing from `output`."""
    return [pat for pat in required_patterns if not re.search(pat, output, re.M)]


def classify_run_outcome(
    *,
    rc: int,
    timed_out: bool,
    output: str,
    expected_rc: int | None = 0,
    required_patterns: tuple[str, ...] = (),
) -> str:
    """Classify a single run into one of the explicit outcome categories."""
    if timed_out:
        return "timeout"
    if re.search(r"types involved:\s*\n(?:Integer [^\n]+\nNum |Num [^\n]+\nInteger )", output):
        return "input_syntax_drift"
    missing = verify_required_markers(output, required_patterns)
    if missing:
        return "changed_result"
    if expected_rc is not None and rc != expected_rc:
        return "changed_result"
    return "reproduced"


def export_revision(rev: str, dest: Path, *, repo_root: Path = REPO_ROOT) -> None:
    """Export a clean git revision snapshot into `dest`."""
    if dest.exists():
        shutil.rmtree(dest)
    dest.mkdir(parents=True)
    archive = subprocess.run(
        ["git", "-C", str(repo_root), "archive", rev],
        stdout=subprocess.PIPE,
        check=True,
    )
    subprocess.run(["tar", "-x", "-C", str(dest)], input=archive.stdout, check=True)


def check_patch_series(
    rev: str,
    patches: tuple[str, ...],
    *,
    repo_root: Path = REPO_ROOT,
    collab_dir: Path = HERE,
) -> dict:
    """Test strict zero-fuzz `git apply` applicability of `patches` onto `rev`."""
    records = []
    overall = "reproduced"
    with TemporaryDirectory() as tmp:
        dest = Path(tmp) / "src"
        export_revision(rev, dest, repo_root=repo_root)
        for patch_name in patches:
            proc = subprocess.run(
                ["git", "apply", "--verbose", str(collab_dir / patch_name)],
                cwd=dest,
                text=True,
                capture_output=True,
            )
            combined = (proc.stdout + proc.stderr).strip()
            offsets = re.findall(r"Hunk #\d+ succeeded at \d+ \(offset [+-]?\d+ lines?\)\.", combined)
            if proc.returncode != 0:
                status = "inapplicable_patch"
                overall = "inapplicable_patch"
            elif offsets:
                status = "reproduced_with_offset"
                if overall == "reproduced":
                    overall = "reproduced_with_offset"
            else:
                status = "reproduced"
            records.append({
                "patch": patch_name,
                "status": status,
                "offsets": offsets,
                "detail": combined,
            })
            if proc.returncode != 0:
                break
    return {"revision": rev, "status": overall, "patches": records}


def build_spec(
    spec: dict,
    builds_dir: Path,
    *,
    compat: bool = True,
    repo_root: Path = REPO_ROOT,
    collab_dir: Path = HERE,
    timeout: int = 300,
) -> dict:
    """Build one historical control, patched build, or mutant in `builds_dir`."""
    name = spec["name"]
    rev = spec["rev"]
    patches = tuple(spec["patches"])
    mutation = spec["mutation"]
    numeric_driver = bool(spec["numeric_driver"])
    dest = builds_dir / name
    export_revision(rev, dest, repo_root=repo_root)
    patch_statuses = []
    for patch_name in patches:
        proc = subprocess.run(
            ["git", "apply", "--verbose", str(collab_dir / patch_name)],
            cwd=dest,
            text=True,
            capture_output=True,
        )
        combined = (proc.stdout + proc.stderr).strip()
        if proc.returncode != 0:
            return {
                "name": name,
                "revision": rev,
                "status": "inapplicable_patch",
                "failed_patch": patch_name,
                "detail": combined,
            }
        offsets = re.findall(r"Hunk #\d+ succeeded at \d+ \(offset [+-]?\d+ lines?\)\.", combined)
        patch_statuses.append({"patch": patch_name, "offsets": offsets})
    if mutation is not None:
        MUTATIONS[mutation](dest)
    compat_files = apply_ocaml5_compat(dest / "src") if compat else 0
    targets = ["src/InvarGenT.native"]
    if numeric_driver:
        shutil.copy2(collab_dir / "thesis-review-39-numeric.ml", dest / "src/JointOracle.ml")
        targets.append("src/JointOracle.native")
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            ["ocamlbuild", "-r", "-use-ocamlfind", "-pkg", "num", *targets],
            cwd=dest,
            text=True,
            capture_output=True,
            timeout=timeout,
        )
        dt = round(time.monotonic() - t0, 2)
    except subprocess.TimeoutExpired:
        return {"name": name, "revision": rev, "status": "timeout", "sec": timeout}
    if proc.returncode != 0:
        tail = "\n".join((proc.stdout + proc.stderr).strip().splitlines()[-12:])
        return {
            "name": name,
            "revision": rev,
            "status": "build_failure",
            "sec": dt,
            "detail": tail,
        }
    return {
        "name": name,
        "revision": rev,
        "status": "reproduced_with_offset" if any(p["offsets"] for p in patch_statuses) else "reproduced",
        "sec": dt,
        "compat_files": compat_files,
        "patches": patch_statuses,
        "compiler": str(dest / "_build/src/InvarGenT.native"),
        "numeric_driver": str(dest / "_build/src/JointOracle.native") if numeric_driver else None,
    }


def stage_collab_dir(
    stage_dir: Path,
    *,
    fixture_rev: str | None = PRE_MIGRATION_FIXTURE_REV,
    repo_root: Path = REPO_ROOT,
    collab_dir: Path = HERE,
) -> Path:
    """Create a fresh staging directory with current `.py` drivers and chosen `.gadt` fixtures."""
    if stage_dir.exists():
        shutil.rmtree(stage_dir)
    stage_dir.mkdir(parents=True)
    for py_file in collab_dir.glob("*.py"):
        shutil.copy2(py_file, stage_dir / py_file.name)
    if fixture_rev is None:
        for gadt in collab_dir.glob("*.gadt"):
            shutil.copy2(gadt, stage_dir / gadt.name)
    else:
        archive = subprocess.run(
            ["git", "-C", str(repo_root), "archive", fixture_rev, "jca/agent-collab"],
            stdout=subprocess.PIPE,
            check=True,
        )
        with TemporaryDirectory() as tmp:
            subprocess.run(["tar", "-x", "-C", tmp], input=archive.stdout, check=True)
            for gadt in (Path(tmp) / "jca/agent-collab").glob("*.gadt"):
                shutil.copy2(gadt, stage_dir / gadt.name)
    return stage_dir


def _to_text(data: str | bytes | None) -> str:
    if data is None:
        return ""
    return data.decode("utf-8", errors="replace") if isinstance(data, bytes) else data


def run_bounded(
    cmd: list[str],
    *,
    cwd: Path,
    timeout: int,
    env: dict[str, str] | None = None,
) -> dict:
    """Run one command with a hard wall-clock bound and return structured output."""
    t0 = time.monotonic()
    try:
        proc = subprocess.run(cmd, cwd=cwd, env=env, text=True, capture_output=True, timeout=timeout)
        return {
            "rc": proc.returncode,
            "timed_out": False,
            "sec": round(time.monotonic() - t0, 2),
            "stdout": proc.stdout,
            "stderr": proc.stderr,
        }
    except subprocess.TimeoutExpired as exc:
        return {
            "rc": 124,
            "timed_out": True,
            "sec": round(time.monotonic() - t0, 2),
            "stdout": _to_text(exc.stdout),
            "stderr": _to_text(exc.stderr),
        }


def run_review_35_budget_sweep(
    builds_dir: Path,
    stage_dir: Path,
    *,
    budgets: tuple[int, ...] = (2, 40, 10000),
    timeout: int = 180,
) -> dict:
    """Sweep `-iterations_timeout` on `separated_result_keys.gadt` with all other flags fixed."""
    sep_src = (stage_dir / "separated_result_keys.gadt").read_text(encoding="utf-8")
    trace_env = dict(os.environ, JCA_TRACE_DEMAND="1", JCA_TRACE_LIVE_GUARD="1")
    sweep: dict[str, dict] = {}
    for variant in ("b56ec02-control", "b56ec02-trace"):
        exe = builds_dir / variant / "_build/src/InvarGenT.native"
        for annot_label, annot_flags in (("plain", ()), ("full_annot", ("-full_annot",))):
            per_budget: dict[str, dict] = {}
            normalized: dict[str, str] = {}
            for budget in budgets:
                with TemporaryDirectory() as tmp:
                    out_dir = Path(tmp)
                    assert_fresh_output_dir(out_dir)
                    src = out_dir / "separated_result_keys.gadt"
                    src.write_text(sep_src, encoding="utf-8")
                    res = run_bounded(
                        [
                            str(exe),
                            "-no_sig",
                            "-no_ml",
                            "-no_verif",
                            *annot_flags,
                            "-iterations_timeout",
                            str(budget),
                            str(src),
                        ],
                        cwd=out_dir,
                        env=trace_env,
                        timeout=timeout,
                    )
                combined = re.sub(
                    r'"[^"]*separated_result_keys\.gadt"',
                    '"<FILE>"',
                    res["stdout"] + res["stderr"],
                )
                normalized[str(budget)] = combined
                req = (r"^ADMISSION_ROUND 0 2$", r"^KEY_COUNT 2$", r"Type mismatch") if variant == "b56ec02-trace" else (r"Type mismatch",)
                status = classify_run_outcome(
                    rc=res["rc"],
                    timed_out=res["timed_out"],
                    output=combined,
                    expected_rc=2,
                    required_patterns=req,
                )
                per_budget[str(budget)] = {
                    "status": status,
                    "rc": res["rc"],
                    "sec": res["sec"],
                    "key_counts": re.findall(r"^KEY_COUNT (\d+)$", combined, re.M),
                    "admission_rounds": re.findall(r"^ADMISSION_ROUND (\d+ \d+)$", combined, re.M),
                    "jumps_true": len(re.findall(r"^JUMP \d+ true.*$", combined, re.M)),
                    "trace_events": len(re.findall(r"^TRACE (?:enter|update|fail) \d+$", combined, re.M)),
                }
            diff_2_40 = (
                list(difflib.unified_diff(normalized["2"].splitlines(), normalized["40"].splitlines(), lineterm=""))
                if "2" in normalized and "40" in normalized
                else []
            )
            diff_40_10k = (
                list(difflib.unified_diff(normalized["40"].splitlines(), normalized["10000"].splitlines(), lineterm=""))
                if "40" in normalized and "10000" in normalized
                else []
            )
            sweep[f"{variant}:{annot_label}"] = {
                "budgets": per_budget,
                "diff_2_40_lines": len(diff_2_40),
                "diff_40_10000_lines": len(diff_40_10k),
            }
    return sweep


def run_negative_controls(builds_dir: Path, stage_dir: Path, *, timeout: int = 180) -> list[dict]:
    """Verify that unpatched/unmutated binaries fail loudly and stale `.ml` is not overwritten."""
    checks = []

    def bin_of(name: str, exe: str = "InvarGenT.native") -> str:
        return str(builds_dir / name / "_build/src" / exe)

    # 1. Review 40 standalone driver flags must reject unpatched controls
    for label, args in (
        ("r40_rows_unpatched", ["thesis-review-40.py", "--rows", bin_of("ea0cf2c-control")]),
        ("r40_trace_unpatched", ["thesis-review-40.py", "--trace", bin_of("f11480e-control")]),
        ("r40_old_trace_unpatched", ["thesis-review-40.py", "--old-trace", bin_of("ea0cf2c-control")]),
    ):
        res = run_bounded([sys.executable, *args], cwd=stage_dir, timeout=timeout)
        checks.append({
            "name": label,
            "status": "negative_control_passed" if (res["rc"] != 0 and not res["timed_out"]) else "negative_control_failed",
            "rc": res["rc"],
        })

    # 2. Direct missing-patch marker checks for reviews 34, 35, 39
    trace_env = dict(os.environ, JCA_TRACE_DEMAND="1", JCA_TRACE_LIVE_GUARD="1")
    for label, build_name, fixture, markers in (
        ("r34_trace_unpatched", "72c1ec3-control", "punctured_key.gadt", (r"^RESULT_KEY ", r"^KEY_ADMISSION ")),
        ("r35_trace_unpatched", "b56ec02-control", "staged_result_keys.gadt", (r"^ADMISSION_ROUND ", r"^KEY_COUNT ")),
        ("r39_trace_unpatched", "ea0cf2c-control", "tied_result_keys.gadt", (r"^TUPLE ",)),
    ):
        with TemporaryDirectory() as tmp:
            out_dir = Path(tmp)
            assert_fresh_output_dir(out_dir)
            src = out_dir / fixture
            src.write_text((stage_dir / fixture).read_text(encoding="utf-8"), encoding="utf-8")
            res = run_bounded(
                [bin_of(build_name), "-no_sig", "-no_ml", "-no_verif", "-full_annot", "-iterations_timeout", "2", str(src)],
                cwd=out_dir,
                env=trace_env,
                timeout=timeout,
            )
            missing = verify_required_markers(res["stdout"] + res["stderr"], markers)
            checks.append({
                "name": label,
                "status": "negative_control_passed" if len(missing) == len(markers) else "negative_control_failed",
                "missing_markers": missing,
            })

    # 3. Stale `.ml` check: historical compiler leaves existing `.ml` untouched without `-overwrite_ml`
    with TemporaryDirectory() as tmp:
        out_dir = Path(tmp)
        src = out_dir / "punctured_key.gadt"
        src.write_text((stage_dir / "punctured_key.gadt").read_text(encoding="utf-8"), encoding="utf-8")
        stale_ml = out_dir / "punctured_key.ml"
        sentinel = 'let () = print_endline "STALE"\n'
        stale_ml.write_text(sentinel, encoding="utf-8")
        res = run_bounded(
            [bin_of("72c1ec3-control"), "-iterations_timeout", "2", "-no_verif", str(src)],
            cwd=out_dir,
            timeout=timeout,
        )
        remained_stale = stale_ml.read_text(encoding="utf-8") == sentinel
        checks.append({
            "name": "stale_ml_preserved_without_overwrite",
            "status": "negative_control_passed" if (res["rc"] == 0 and remained_stale) else "negative_control_failed",
            "rc": res["rc"],
            "ml_remained_stale": remained_stale,
        })

    return checks


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--work-dir", type=Path, help="Isolated scratch directory outside the worktree")
    parser.add_argument("--check-patches", action="store_true", help="Check exact zero-fuzz patch applicability on pinned revisions and HEAD")
    parser.add_argument("--build", action="store_true", help="Build all historical controls, patched builds, and mutants")
    parser.add_argument("--raw-nocompat", action="store_true", help="Also build 72c1ec3 without OCaml 5 compat to verify the build-failure control")
    parser.add_argument("--run", action="store_true", help="Run the selected reviews and review 35 budget sweep")
    parser.add_argument("--review", action="append", choices=("34", "35", "39", "40", "all"), default=[], help="Select reviews for --run (default: all)")
    parser.add_argument("--negative-controls", action="store_true", help="Run unpatched-control and stale-output negative checks")
    parser.add_argument("--current-fixtures", action="store_true", help="Use current worktree HEAD fixtures instead of pre-#158 d2300500 fixtures")
    parser.add_argument("--current-compiler", type=Path, help="Run the separate current-compiler comparison column against this binary")
    parser.add_argument("--timeout", type=int, default=300, help="Per-command wall-clock timeout in seconds (default: 300)")
    parser.add_argument("--json", type=Path, help="Write the structured outcome matrix to this JSON path")
    args = parser.parse_args(argv)

    if not any((args.check_patches, args.build, args.run, args.negative_controls, args.current_compiler)):
        parser.error("Select at least one action: --check-patches, --build, --run, --negative-controls, or --current-compiler")

    report: dict = {"fixture_revision": "HEAD" if args.current_fixtures else PRE_MIGRATION_FIXTURE_REV}

    if args.check_patches:
        patch_matrix = []
        for spec in BUILD_SPECS:
            if spec["patches"]:
                patch_matrix.append({"build": spec["name"], **check_patch_series(spec["rev"], tuple(spec["patches"]))})
        patch_matrix.append({"build": "HEAD-all-individual", "checks": [check_patch_series("HEAD", (p,)) for p in ALL_PATCHES]})
        report["patch_applicability"] = patch_matrix
        for entry in patch_matrix[:-1]:
            print(f"[PATCH] {entry['build']:18s} @ {entry['revision']}: {entry['status']}", flush=True)
        head_fail = sum(1 for c in patch_matrix[-1]["checks"] if c["status"] == "inapplicable_patch")
        print(f"[PATCH] HEAD individual checks: {head_fail}/{len(ALL_PATCHES)} inapplicable_patch", flush=True)

    builds_dir: Path | None = None
    if args.build or args.run or args.negative_controls:
        if not args.work_dir:
            parser.error("--work-dir is required for --build, --run, and --negative-controls")
        assert_outside_repo(args.work_dir)
        args.work_dir.mkdir(parents=True, exist_ok=True)
        builds_dir = args.work_dir / "builds"
        builds_dir.mkdir(parents=True, exist_ok=True)

    if args.build:
        assert builds_dir is not None
        build_results = []
        if args.raw_nocompat:
            raw_spec = {"name": "72c1ec3-raw-nocompat", "rev": "72c1ec3", "patches": (), "mutation": None, "numeric_driver": False}
            res = build_spec(raw_spec, builds_dir, compat=False, timeout=args.timeout)
            build_results.append(res)
            print(f"[BUILD] {res['name']:24s}: {res['status']}", flush=True)
        for spec in BUILD_SPECS:
            res = build_spec(spec, builds_dir, compat=True, timeout=args.timeout)
            build_results.append(res)
            print(f"[BUILD] {res['name']:24s}: {res['status']}", flush=True)
        report["builds"] = build_results

    if args.run or args.negative_controls:
        assert builds_dir is not None and args.work_dir is not None
        stage_dir = stage_collab_dir(
            args.work_dir / ("stage-head" if args.current_fixtures else "stage-d2300500"),
            fixture_rev=None if args.current_fixtures else PRE_MIGRATION_FIXTURE_REV,
        )
        selected = set(args.review or ["all"])
        if "all" in selected:
            selected = {"34", "35", "39", "40"}

        def bin_of(name: str, exe: str = "InvarGenT.native") -> str:
            return str(builds_dir / name / "_build/src" / exe)

        if args.run:
            runs = []
            plan: list[tuple[str, list[str], int]] = []
            if "34" in selected:
                plan.append((
                    "r34_full",
                    [
                        sys.executable, "thesis-review-34.py", bin_of("72c1ec3-control"),
                        "--original", bin_of("772b9b4-control"),
                        "--before", bin_of("4fd76e5-control"),
                        "--trace", bin_of("72c1ec3-trace"),
                        "--unchecked", bin_of("72c1ec3-unchecked"),
                    ],
                    max(args.timeout, 600),
                ))
            if "35" in selected:
                plan.append((
                    "r35_full",
                    [
                        sys.executable, "thesis-review-35.py", bin_of("b56ec02-control"),
                        "--before", bin_of("72c1ec3-control"),
                        "--trace", bin_of("b56ec02-trace"),
                        "--circular", bin_of("b56ec02-circular"),
                    ],
                    max(args.timeout, 600),
                ))
            if "39" in selected:
                plan.extend([
                    ("r39_numeric_control", [sys.executable, "thesis-review-39.py", "--numeric-driver", bin_of("ea0cf2c-control", "JointOracle.native")], args.timeout),
                    ("r39_prob548_trace", [sys.executable, "thesis-review-39.py", "--numeric-driver", bin_of("ea0cf2c-trace", "JointOracle.native"), "--problem", "548"], 60),
                    ("r39_compiler_trace_mutants", [
                        sys.executable, "thesis-review-39.py", bin_of("ea0cf2c-control"),
                        "--trace", bin_of("ea0cf2c-trace"),
                        "--input-mutant", bin_of("ea0cf2c-input-mutant"),
                        "--witness-mutant", bin_of("ea0cf2c-witness-mutant"),
                    ], args.timeout),
                    ("r39_double_hinge", [sys.executable, "thesis-review-39.py", bin_of("ea0cf2c-control"), "--double-hinge"], args.timeout),
                    ("r39_before_interior", [
                        sys.executable, "thesis-review-39.py", bin_of("ea0cf2c-control"),
                        "--interior", "--before", bin_of("e3b1348-control"),
                        "--trace", bin_of("ea0cf2c-trace"),
                    ], max(args.timeout, 600)),
                ])
            if "40" in selected:
                plan.extend([
                    ("r40_rows", [sys.executable, "thesis-review-40.py", "--rows", bin_of("ea0cf2c-rows")], 120),
                    ("r40_trace", [sys.executable, "thesis-review-40.py", "--trace", bin_of("f11480e-trace")], 240),
                    ("r40_old_trace", [sys.executable, "thesis-review-40.py", "--old-trace", bin_of("ea0cf2c-trace")], max(args.timeout, 300)),
                    ("r40_numeric_f11480e", [sys.executable, "thesis-review-40.py", "--numeric-driver", bin_of("f11480e-control", "JointOracle.native")], 120),
                    ("r40_compiler_chains_uncond", [
                        sys.executable, "thesis-review-40.py",
                        "--compiler", bin_of("f11480e-control"), "--chains",
                        "--unconditional", bin_of("de5fd6a-control"),
                    ], max(args.timeout, 360)),
                    ("r40_compiler_before", [
                        sys.executable, "thesis-review-40.py",
                        "--compiler", bin_of("f11480e-control"),
                        "--before", bin_of("ea0cf2c-control"),
                    ], max(args.timeout, 420)),
                ])
            for label, cmd, cap in plan:
                res = run_bounded(cmd, cwd=stage_dir, timeout=cap)
                req = (r"refuting cases projected 1",) if label == "r39_prob548_trace" else ()
                status = classify_run_outcome(
                    rc=res["rc"],
                    timed_out=res["timed_out"],
                    output=res["stdout"] + res["stderr"],
                    expected_rc=0,
                    required_patterns=req,
                )
                runs.append({"name": label, "status": status, "rc": res["rc"], "sec": res["sec"]})
                print(f"[RUN]   {label:28s}: {status} (rc={res['rc']}, {res['sec']}s)", flush=True)
            report["runs"] = runs
            if "35" in selected:
                report["review_35_budgets"] = run_review_35_budget_sweep(builds_dir, stage_dir, timeout=args.timeout)
                for key, entry in report["review_35_budgets"].items():
                    statuses = {b: d["status"] for b, d in entry["budgets"].items()}
                    print(f"[R35]   {key:28s}: {statuses} diff(2,40)={entry['diff_2_40_lines']} diff(40,10k)={entry['diff_40_10000_lines']}", flush=True)

        if args.negative_controls:
            negs = run_negative_controls(builds_dir, stage_dir, timeout=args.timeout)
            report["negative_controls"] = negs
            for entry in negs:
                print(f"[NEG]   {entry['name']:36s}: {entry['status']}", flush=True)

    if args.current_compiler:
        cur = args.current_compiler.resolve(strict=True)
        res = run_bounded(
            [
                sys.executable,
                str(HERE / "replay-all.py"),
                "--compiler", str(cur),
                "--check-timeout", "60000",
                "--only", r"^thesis-review-(34|35|39|40)\.py$",
            ],
            cwd=HERE,
            timeout=args.timeout,
        )
        report["current_compiler_comparison"] = {
            "compiler": str(cur),
            "rc": res["rc"],
            "sec": res["sec"],
            "summary_lines": [line.strip() for line in res["stdout"].splitlines() if "replay:" in line],
        }
        print(f"[CUR]   replay-all (34,35,39,40): rc={res['rc']} ({res['sec']}s)", flush=True)
        for line in report["current_compiler_comparison"]["summary_lines"]:
            print(f"        {line}", flush=True)

    if args.json:
        assert_outside_repo(args.json)
        args.json.parent.mkdir(parents=True, exist_ok=True)
        args.json.write_text(json.dumps(report, indent=2), encoding="utf-8")

    # Exit non-zero if any requested check unexpectedly failed.
    failed = False
    for entry in report.get("runs", ()):
        if entry["status"] not in {"reproduced", "reproduced_with_offset"}:
            failed = True
    for entry in report.get("negative_controls", ()):
        if entry["status"] != "negative_control_passed":
            failed = True
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())

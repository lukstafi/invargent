#!/usr/bin/env python3
"""FSCD E1: extract typing-constraint shapes over the pinned InvarGenT corpus.

Checked input boundary (closed allowlist, fail closed):
- Manifest: `bench/programs_0014e1ea.tsv` by default, five tab-separated columns
  (`name`, `tier`, `flags`, `tags`, `note`), blank lines and column-1 `#`
  comments skipped. Any other column count, empty name, duplicate name,
  unknown tier, unknown/malformed tag, missing fixture,
  or unrecognized compiler flag token fails closed.
- The pinned manifest reads `equal1_wrong`, `equal_assert` and the five
  `liquid_fft*` programs that use `Ref` from `bench/examples_0014e1ea/`, and all
  other fixtures from `examples/`.
  An explicit --examples-dir supplies the entire corpus.
- Historical comparison: reads `decaa1eb21e2e58736cba3973faf25fd3ffe192c`
  from local Git objects (`examples/*.gadt` and its four-column
  `bench/programs.tsv`: `name`, `tier`, `flags`, `note`). Fails closed if
  the historical commit or manifest schema does not match.
- Deliberately excluded from corpus execution: the 57 non-manifest `.gadt`
  files under `examples/` (slide snippets, diagnostic controls, exact and
  existential-floor controls); they appear only in the historical population
  reconciliation.

Output boundary: use a trusted output directory and stable inputs. The five
fixed output names below use ordinary file opens. They create absent files,
truncate regular files and follow symlinks. FIFOs, devices, descriptor
paths and other special files get OS semantics and may block or fail.
Executable digests identify the files run. An enclosing checkout's HEAD
describes its location and cannot establish a binary's build revision.

Schema 2 records every omitted stub before projection. Branch and variable
IDs refer to the parent attempt. Freshness covers all non-stub branches,
including those outside a component. A non-variable has no binder or
freshness claim. E2 checks the evidence before stripping an anchor.

E1 -> E2 one-implication eligibility boundary (`def:jcaqp`, `prop:certificate`,
`lean/JCA/Decision/Interface.lean`):
- `eligible_direct_strict`: whole normalized definition with exactly one
  counted positive branch, zero `CFalse` / `NotEx` / `RetType` / `PredVarU` /
  `PredVarB` / `alien_atom` / `alien` subterm / `Extype` obligations, all
  occurring variables bound once in the prefix with `Type_sort`, consistent
  ranked symbol arities, acyclic term graph, and at least one nullary constant.
- `eligible_after_anchor_strip`: same as above except that the sole
  non-equation atom is a single outermost defining `PredVarU(chi, TVar b)` in
  the premise (no `PredVarU` in conclusion, no `PredVarB`, no extra branches
  other than the vacuous `[] => [PredVarU(chi, TVar a)]` instantiation stub),
  requiring only the `prop:translation` anchor-to-existential step (`b` moved
  from outer `All` to leading `Exists`, matching `TermAbd.ml:79`).
- `eligible_component_only`: a single-branch connected component of a
  multi-branch definition that satisfies the structural conditions above;
  labeled `standalone_typability_not_implied = true`.
- `requires_translation`: every other exported one-implication definition,
  component, or `one_conditional_with_shape` record (a definition with
  exactly one conditional branch plus one or more unconditional shape
  branches, preserved individually in `unconditional_shape_branches` and
  flagged with `unconditional_shape_branch`), carrying the full list of
  `unsupported_reasons` (never erasing unsupported atoms or negative /
  empty-conclusion branches).
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import csv
import hashlib
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile
from types import SimpleNamespace

BENCH_DIR = Path(__file__).resolve().parent
ROOT = BENCH_DIR.parent
if str(BENCH_DIR) not in sys.path:
    sys.path.insert(0, str(BENCH_DIR))

import evaluate  # noqa: E402

HISTORICAL_REV = "decaa1eb21e2e58736cba3973faf25fd3ffe192c"
PINNED_CORPUS_REV = "0014e1ea1de61a409e738308fa549aa640d03e7c"
PINNED_MANIFEST_BLOB = "0f955283812cc1c72067a1a6f2e664537963f3d8"
# Keep the corpus revision's programs.tsv available in shallow checkouts.
PINNED_MANIFEST = BENCH_DIR / "programs_0014e1ea.tsv"
# The live examples no longer declare Zero on the built-in Int, and they declare Ref.
PINNED_EXAMPLE_OVERRIDES = BENCH_DIR / "examples_0014e1ea"
PINNED_OVERRIDE_NAMES = frozenset({
    "equal1_wrong", "equal_assert", "liquid_fft", "liquid_fft_full",
    "liquid_fft_full_asserted", "liquid_fft_simpler", "liquid_fft_tests"})

DEFAULT_MAIN_BIN = ROOT / "_build" / "default" / "src" / "Main.exe"
DEFAULT_PROBE_BIN = ROOT / "_build" / "default" / "src" / "ShapeProbe.exe"
DEFAULT_OUT_DIR = BENCH_DIR / "results" / "constraint_shapes"

# Built-in ranked type constructors always present in InvarGenT's type language.
BUILTIN_TYPES: list[tuple[str, int]] = [
    ("Bool", 0),
    ("Bytes", 0),
    ("Char", 0),
    ("Float", 0),
    ("Int", 0),
    ("String", 0),
    ("Integer", 1),
    ("Num", 1),
]

# Allowed manifest flag tokens (validated against ShapeProbe/Main CLI).
KNOWN_MANIFEST_FLAGS: dict[str, int] = {
    "-allow_dead_code": 0,
    "-force_no_dead_code": 0,
    "-full_annot": 0,
    "-keep_assert_false": 0,
    "-only_off_by_1": 0,
    "-prefer_bound_to_local": 0,
    "-prefer_bound_to_outer": 0,
    "-prefer_guess": 0,
    "-richer_answers": 0,
    "-same_with_assertions": 0,
    "-stronger_pruning": 0,
    "-more_existential": 0,
    "-iterations_timeout": 1,
    "-num_abduction_rotations": 1,
    "-num_abduction_timeout": 1,
    "-term_abduction_timeout": 1,
    "-term_abduction_fail": 1,
}


def validate_flags(program: str, raw_flags: str) -> list[str]:
    """Parse and fail-closed validate a manifest flags cell."""
    tokens = shlex.split(raw_flags) if raw_flags.strip() else []
    i = 0
    while i < len(tokens):
        tok = tokens[i]
        if tok not in KNOWN_MANIFEST_FLAGS:
            raise ValueError(f"{program}: unrecognized manifest flag {tok!r}")
        arity = KNOWN_MANIFEST_FLAGS[tok]
        if i + arity >= len(tokens):
            raise ValueError(f"{program}: flag {tok!r} missing {arity} argument(s)")
        for j in range(1, arity + 1):
            arg = tokens[i + j]
            if not arg.lstrip("-").isdigit():
                raise ValueError(
                    f"{program}: expected integer argument for {tok!r}, got {arg!r}"
                )
        i += 1 + arity
    return tokens


def load_validated_manifest(
    manifest_path: Path | None = None,
    examples_dir: Path | None = None,
) -> list[dict]:
    """Load the manifest with duplicate, tier, fixture, and flag checks."""
    mpath = manifest_path or PINNED_MANIFEST
    edir = examples_dir or (ROOT / "examples")
    raw_rows = evaluate.one_search(evaluate.load_programs(str(mpath)))
    if not raw_rows:
        raise ValueError(f"{mpath}: manifest has no program rows")
    seen: set[str] = set()
    rows: list[dict] = []
    for name, tier, flags_str, tags_str, note in raw_rows:
        if name in seen:
            raise ValueError(f"{mpath}: duplicate manifest row {name!r}")
        seen.add(name)
        if tier not in evaluate.KNOWN_TIERS:
            raise ValueError(f"{mpath}: {name}: unknown tier {tier!r}")
        flags = validate_flags(name, flags_str)
        tags = sorted(evaluate.parse_tags(tags_str, program=name))
        if (examples_dir is None and mpath == PINNED_MANIFEST
                and name in PINNED_OVERRIDE_NAMES):
            gadt_path = PINNED_EXAMPLE_OVERRIDES / f"{name}.gadt"
        else:
            gadt_path = edir / f"{name}.gadt"
        if not gadt_path.is_file():
            raise ValueError(f"{mpath}: {name}: missing fixture {gadt_path}")
        rows.append(
            {
                "program": name,
                "tier": tier,
                "flags_raw": evaluate.normalize_flags(flags_str),
                "flags": flags,
                "tags": tags,
                "note": note,
                "gadt_path": gadt_path,
            }
        )
    return rows


def git_repo_root(start: Path = ROOT) -> Path:
    """Locate the enclosing Git checkout."""
    cur = start.resolve()
    for cand in (cur, *cur.parents):
        if (cand / ".git").exists():
            return cand
    return cur


def git_history_root(start: Path = ROOT) -> Path:
    """The directory to run git in. Read no file of the tree there: a sandbox would not see it.

    Dune hides the checkout from its sandboxes behind an empty .git file, which no checkout has,
    and names the source tree in DUNE_SOURCEROOT. `dune exec` sets that variable too, so it
    counts only behind such a file."""
    root = git_repo_root(start)
    marker = root / ".git"
    if marker.is_file() and marker.stat().st_size == 0 and "DUNE_SOURCEROOT" in os.environ:
        return git_repo_root(Path(os.environ["DUNE_SOURCEROOT"]))
    return root


def git_output(args: list[str], cwd: Path | None = None) -> str:
    repo = git_history_root(cwd if cwd is not None else ROOT)
    proc = subprocess.run(
        ["git"] + args,
        cwd=str(repo),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"git {' '.join(args)} failed ({proc.returncode}): {proc.stderr.strip()}"
        )
    return proc.stdout


def parse_historical_manifest_4col(text: str) -> dict[str, dict]:
    """Parse decaa1eb's 4-column bench/programs.tsv fail-closed."""
    entries: dict[str, dict] = {}
    for lineno, line in enumerate(text.splitlines(), 1):
        if not line.strip() or line.startswith("#"):
            continue
        parts = line.rstrip("\r\n").split("\t")
        if len(parts) != 4 or not parts[0]:
            raise ValueError(
                f"historical manifest line {lineno}: expected 4 tab-separated columns"
            )
        name, tier, flags_str, note = parts
        if name in entries:
            raise ValueError(f"historical manifest: duplicate row {name!r}")
        entries[name] = {
            "program": name,
            "tier": tier,
            "flags": evaluate.normalize_flags(flags_str),
            "note": note,
        }
    return entries


def compute_historical_comparison(
    current_rows: list[dict],
    *,
    historical_rev: str = HISTORICAL_REV,
    corpus_rev: str = PINNED_CORPUS_REV,
    repo_root: Path = ROOT,
) -> dict:
    """Compute exact population, blob, and flag diffs from Git objects."""
    hist_tree = git_output(["ls-tree", f"{historical_rev}:examples/"], cwd=repo_root)
    hist_examples: dict[str, str] = {}
    for line in hist_tree.splitlines():
        if not line.strip():
            continue
        meta, fname = line.split("\t", 1)
        if fname.endswith(".gadt"):
            blob = meta.split()[2]
            hist_examples[fname[:-5]] = blob

    curr_tree = git_output(["ls-tree", f"{corpus_rev}:examples/"], cwd=repo_root)
    curr_examples: dict[str, str] = {}
    for line in curr_tree.splitlines():
        if not line.strip():
            continue
        meta, fname = line.split("\t", 1)
        if fname.endswith(".gadt"):
            blob = meta.split()[2]
            curr_examples[fname[:-5]] = blob

    hist_manifest_text = git_output(
        ["show", f"{historical_rev}:bench/programs.tsv"], cwd=repo_root
    )
    hist_manifest = parse_historical_manifest_4col(hist_manifest_text)
    curr_manifest = {r["program"]: r for r in current_rows}

    hist_ex_set = set(hist_examples)
    hist_m_set = set(hist_manifest)
    curr_m_set = set(curr_manifest)
    curr_ex_set = set(curr_examples)

    common = sorted(hist_ex_set & curr_m_set)
    hist_outside = sorted(hist_ex_set - curr_m_set)
    curr_new = sorted(curr_m_set - hist_ex_set)
    promoted_from_examples = sorted((hist_ex_set & curr_m_set) - hist_m_set)
    hist_without_flags = sorted(hist_ex_set - hist_m_set)
    curr_non_manifest_examples = sorted(curr_ex_set - curr_m_set)

    changed_blobs = sorted(
        name for name in common if hist_examples[name] != curr_examples.get(name)
    )
    unchanged_blobs = sorted(
        name for name in common if hist_examples[name] == curr_examples.get(name)
    )

    changed_flags: list[dict] = []
    for name in sorted(hist_m_set & curr_m_set):
        old_f = hist_manifest[name]["flags"]
        new_f = curr_manifest[name]["flags_raw"]
        if old_f != new_f:
            changed_flags.append(
                {
                    "program": name,
                    "historical_flags": old_f,
                    "current_flags": new_f,
                }
            )

    return {
        "historical_rev": historical_rev,
        "corpus_rev": corpus_rev,
        "counts": {
            "historical_example_sources": len(hist_ex_set),
            "historical_manifest_entries": len(hist_m_set),
            "current_example_sources": len(curr_ex_set),
            "current_manifest_entries": len(curr_m_set),
            "common_historical_sources_and_current_manifest": len(common),
            "historical_sources_outside_current_manifest": len(hist_outside),
            "current_manifest_absent_from_historical_sources": len(curr_new),
            "historical_sources_promoted_into_manifest": len(promoted_from_examples),
            "historical_sources_without_historical_manifest_flags": len(
                hist_without_flags
            ),
            "common_names_with_changed_source_blobs": len(changed_blobs),
            "common_names_with_unchanged_source_blobs": len(unchanged_blobs),
            "historical_manifest_entries_with_changed_flags": len(changed_flags),
            "historical_manifest_entries_removed": len(hist_m_set - curr_m_set),
            "current_examples_outside_manifest": len(curr_non_manifest_examples),
        },
        "historical_sources_outside_current_manifest": hist_outside,
        "current_manifest_absent_from_historical_sources": curr_new,
        "historical_sources_promoted_into_manifest": promoted_from_examples,
        "historical_sources_without_historical_manifest_flags": hist_without_flags,
        "common_names_with_changed_source_blobs": changed_blobs,
        "historical_manifest_entries_with_changed_flags": changed_flags,
        "comparison_note": (
            "At decaa1eb (when the E1 placeholder named 244 programs), "
            "examples/*.gadt held 244 files while bench/programs.tsv held 221 "
            "four-column rows; 23 historical files had no documented manifest "
            "flags, 172 of the 225 overlapping files changed in content, and "
            "the extractor is not back-ported to decaa1eb's compiler. "
            "Accordingly, E1 measures the pinned 250-row bench/programs.tsv "
            "corpus and publishes exact Git membership, blob, and flag "
            "differences rather than a cross-revision metric delta."
        ),
    }


# ---------------------------------------------------------------------------
# Term depth, Type-sort MGU, Constructor sharing, Branch & Prefix metrics
# ---------------------------------------------------------------------------


def type_term_depth(term: dict) -> int:
    """Tree depth matching jca/agent-collab/round-48-programs.py:
    variables, nullary constructors, and alien leaves have depth 0;
    compound constructors and arrows have depth 1 + max(child depths)."""
    k = term["k"]
    if k in ("var", "alien"):
        return 0
    if k == "fun":
        return 1 + max(type_term_depth(term["dom"]), type_term_depth(term["cod"]))
    if k in ("cons", "extype"):
        args = term["args"]
        if not args:
            return 0
        return 1 + max(type_term_depth(a) for a in args)
    raise ValueError(f"unknown term kind {k!r}")


def term_vars(term: dict) -> set[int]:
    k = term["k"]
    if k == "var":
        return {term["v"]}
    if k == "alien":
        return set(term["vars"])
    if k == "fun":
        return term_vars(term["dom"]) | term_vars(term["cod"])
    if k in ("cons", "extype"):
        out: set[int] = set()
        for a in term["args"]:
            out |= term_vars(a)
        return out
    raise ValueError(f"unknown term kind {k!r}")


def term_has_alien(term: dict) -> bool:
    k = term["k"]
    if k == "alien":
        return True
    if k == "var":
        return False
    if k == "fun":
        return term_has_alien(term["dom"]) or term_has_alien(term["cod"])
    if k in ("cons", "extype"):
        return any(term_has_alien(a) for a in term["args"])
    raise ValueError(f"unknown term kind {k!r}")


def term_has_extype(term: dict) -> bool:
    k = term["k"]
    if k == "extype":
        return True
    if k in ("var", "alien"):
        return False
    if k == "fun":
        return term_has_extype(term["dom"]) or term_has_extype(term["cod"])
    if k == "cons":
        return any(term_has_extype(a) for a in term["args"])
    raise ValueError(f"unknown term kind {k!r}")


def atom_vars(atom: dict) -> set[int]:
    k = atom["k"]
    if k == "eqty":
        return term_vars(atom["lhs"]) | term_vars(atom["rhs"])
    if k == "cfalse":
        return set()
    if k == "pred_u":
        return term_vars(atom["arg"])
    if k == "pred_b":
        return term_vars(atom["arg"]) | term_vars(atom["param"])
    if k == "notex":
        return term_vars(atom["arg"])
    if k == "rettype":
        return term_vars(atom["lhs"]) | term_vars(atom["rhs"])
    if k == "alien_atom":
        return set(atom["vars"])
    raise ValueError(f"unknown atom kind {k!r}")


def _apply_subst(term: dict, subst: dict[int, dict]) -> dict:
    k = term["k"]
    if k == "var":
        v = term["v"]
        if v in subst:
            return _apply_subst(subst[v], subst)
        return term
    if k == "alien":
        return term
    if k == "fun":
        return {
            "k": "fun",
            "dom": _apply_subst(term["dom"], subst),
            "cod": _apply_subst(term["cod"], subst),
        }
    if k in ("cons", "extype"):
        out = dict(term)
        out["args"] = [_apply_subst(a, subst) for a in term["args"]]
        return out
    raise ValueError(f"unknown term kind {k!r}")


def unify_type_eqs(eqs: list[tuple[dict, dict]]) -> dict[int, dict] | None:
    """Compute an idempotent MGU over Type_sort term equations.
    Returns None on clash or occurs check."""
    subst: dict[int, dict] = {}
    work = list(eqs)
    while work:
        lhs, rhs = work.pop()
        lhs = _apply_subst(lhs, subst)
        rhs = _apply_subst(rhs, subst)
        if lhs == rhs:
            continue
        if lhs["k"] == "var":
            v = lhs["v"]
            if v in term_vars(rhs):
                return None
            subst[v] = rhs
        elif rhs["k"] == "var":
            v = rhs["v"]
            if v in term_vars(lhs):
                return None
            subst[v] = lhs
        elif lhs["k"] == "fun" and rhs["k"] == "fun":
            work.append((lhs["dom"], rhs["dom"]))
            work.append((lhs["cod"], rhs["cod"]))
        elif (
            lhs["k"] == "cons"
            and rhs["k"] == "cons"
            and lhs["name"] == rhs["name"]
            and len(lhs["args"]) == len(rhs["args"])
        ):
            for a, b in zip(lhs["args"], rhs["args"]):
                work.append((a, b))
        elif (
            lhs["k"] == "extype"
            and rhs["k"] == "extype"
            and lhs["id"] == rhs["id"]
            and len(lhs["args"]) == len(rhs["args"])
        ):
            for a, b in zip(lhs["args"], rhs["args"]):
                work.append((a, b))
        elif (
            lhs["k"] == "alien"
            and rhs["k"] == "alien"
            and lhs["sort"] == rhs["sort"]
            and lhs["text"] == rhs["text"]
        ):
            continue
        else:
            return None
    return {v: _apply_subst(t, subst) for v, t in subst.items()}


def analyze_declarations(decls: dict | None) -> dict:
    """Analyze reconstructed constructor result indices from Infer.program_declarations."""
    if decls is None:
        return {
            "declared_datatypes": 0,
            "named_constructors": 0,
            "extype_constructors": 0,
            "multi_index_constructors": 0,
            "type_only_constructors": 0,
            "mixed_sort_constructors": 0,
            "constructors_with_shared_var_any": 0,
            "constructors_with_shared_type_var": 0,
            "constructors_with_compound_shared_type_var": 0,
            "total_result_index_positions": 0,
            "shared_result_index_positions_any": 0,
            "total_type_index_positions": 0,
            "shared_type_index_positions": 0,
            "shared_vars_any_total": 0,
            "shared_type_vars_total": 0,
            "constructors_with_residual_phi": 0,
            "constructors_with_residual_type_eq": 0,
            "max_constructor_type_index_depth": None,
            "constructor_type_index_depths": [],
            "constructor_details": [],
        }

    dt_sorts: dict[str, list[str]] = {}
    for dt in decls["datatypes"]:
        dt_sorts[dt["name"]] = list(dt["sorts"])

    named = [c for c in decls["constructors"] if not c["is_extype"]]
    extypes = [c for c in decls["constructors"] if c["is_extype"]]

    multi_index = 0
    type_only = 0
    mixed_sort = 0
    shared_any_c = 0
    shared_type_c = 0
    compound_shared_type_c = 0
    total_pos = 0
    shared_pos_any = 0
    total_type_pos = 0
    shared_type_pos = 0
    shared_vars_any_total = 0
    shared_type_vars_total = 0
    res_phi_c = 0
    res_type_eq_c = 0
    depths: list[int] = []
    details: list[dict] = []

    for c in named:
        vars_by_id = {v["id"]: v for v in c["vars"]}
        res_indices = c["result_indices"]
        res_fvs = c["result_index_fvs"]
        sorts = dt_sorts.get(c["datatype"], [])
        if len(sorts) != len(res_indices):
            sorts = []
            for t in res_indices:
                if t["k"] == "var":
                    sorts.append(vars_by_id[t["v"]]["sort"])
                elif t["k"] == "alien":
                    sorts.append(t["sort"])
                else:
                    sorts.append("type")

        n_idx = len(res_indices)
        total_pos += n_idx
        if n_idx >= 2:
            multi_index += 1

        has_non_type_sort = any(s != "type" for s in sorts) or any(
            v["sort"] != "type" for v in c["vars"]
        ) or any(a["k"] == "alien_atom" for a in c["residual_phi"]) or any(
            term_has_alien(t) for t in res_indices
        )
        if has_non_type_sort:
            mixed_sort += 1
        else:
            type_only += 1

        if c["residual_phi"]:
            res_phi_c += 1
        if c["has_residual_type_eq"]:
            res_type_eq_c += 1

        # Distinct-position sharing (repetition within one index does not count).
        pos_var_sets = [set(fvs) for fvs in res_fvs]
        var_pos_count: Counter[int] = Counter()
        for pset in pos_var_sets:
            for vid in pset:
                var_pos_count[vid] += 1
        shared_vars_any = {vid for vid, cnt in var_pos_count.items() if cnt >= 2}
        affected_pos_any = sum(1 for pset in pos_var_sets if pset & shared_vars_any)
        if shared_vars_any:
            shared_any_c += 1
            shared_pos_any += affected_pos_any
            shared_vars_any_total += len(shared_vars_any)

        # Type-only index positions and Type_sort variable sharing.
        type_positions = [i for i, s in enumerate(sorts) if s == "type"]
        total_type_pos += len(type_positions)
        type_pos_depths = {i: type_term_depth(res_indices[i]) for i in type_positions}
        for i in type_positions:
            depths.append(type_pos_depths[i])

        type_pos_var_sets = {
            i: {vid for vid in pos_var_sets[i] if vars_by_id[vid]["sort"] == "type"}
            for i in type_positions
        }
        type_var_pos_count: Counter[int] = Counter()
        for pset in type_pos_var_sets.values():
            for vid in pset:
                type_var_pos_count[vid] += 1
        shared_type_vars = {vid for vid, cnt in type_var_pos_count.items() if cnt >= 2}
        affected_type_pos = sum(
            1 for pset in type_pos_var_sets.values() if pset & shared_type_vars
        )
        has_compound_shared = any(
            (type_pos_var_sets[i] & shared_type_vars) and type_pos_depths[i] >= 1
            for i in type_positions
        )
        if shared_type_vars:
            shared_type_c += 1
            shared_type_pos += affected_type_pos
            shared_type_vars_total += len(shared_type_vars)
        if has_compound_shared:
            compound_shared_type_c += 1

        details.append(
            {
                "name": c["name"],
                "datatype": c["datatype"],
                "arity_indices": n_idx,
                "sorts": sorts,
                "type_only": not has_non_type_sort,
                "max_type_index_depth": max(type_pos_depths.values())
                if type_pos_depths
                else None,
                "shared_vars_any": len(shared_vars_any),
                "shared_type_vars": len(shared_type_vars),
                "compound_shared_type_var": has_compound_shared,
                "residual_phi_count": len(c["residual_phi"]),
                "has_residual_type_eq": c["has_residual_type_eq"],
            }
        )

    return {
        "declared_datatypes": len(
            [d for d in decls["datatypes"] if not d["is_extype"]]
        ),
        "named_constructors": len(named),
        "extype_constructors": len(extypes),
        "multi_index_constructors": multi_index,
        "type_only_constructors": type_only,
        "mixed_sort_constructors": mixed_sort,
        "constructors_with_shared_var_any": shared_any_c,
        "constructors_with_shared_type_var": shared_type_c,
        "constructors_with_compound_shared_type_var": compound_shared_type_c,
        "total_result_index_positions": total_pos,
        "shared_result_index_positions_any": shared_pos_any,
        "total_type_index_positions": total_type_pos,
        "shared_type_index_positions": shared_type_pos,
        "shared_vars_any_total": shared_vars_any_total,
        "shared_type_vars_total": shared_type_vars_total,
        "constructors_with_residual_phi": res_phi_c,
        "constructors_with_residual_type_eq": res_type_eq_c,
        "max_constructor_type_index_depth": max(depths) if depths else None,
        "constructor_type_index_depths": depths,
        "constructor_details": details,
    }


def is_unconditional_fo_branch(br: dict) -> bool:
    """True when a branch premise has no first-order atoms (only optional PredVarU)."""
    return not any(a["k"] != "pred_u" for a in br["prem"])
def classify_branch(br: dict) -> str:
    """Classify one normalized (prem, concl) branch."""
    prem = br["prem"]
    concl = br["concl"]
    if not concl:
        return "empty_concl"
    if any(a["k"] == "cfalse" for a in concl):
        return "cfalse"
    if not prem and len(concl) == 1 and concl[0]["k"] == "pred_u":
        return "stub"
    return "counted_positive"


def collapse_prefix_blocks(blocks: list[dict]) -> list[dict]:
    """Drop empty blocks and merge consecutive blocks of the same polarity."""
    out: list[dict] = []
    for blk in blocks:
        vs = list(blk["vars"])
        if not vs:
            continue
        if out and out[-1]["quant"] == blk["quant"]:
            out[-1] = {
                "quant": out[-1]["quant"],
                "vars": out[-1]["vars"] + vs,
            }
        else:
            out.append({"quant": blk["quant"], "vars": vs})
    return out


def prefix_metrics(blocks: list[dict]) -> dict:
    collapsed = collapse_prefix_blocks(blocks)
    n = len(collapsed)
    sig = "".join("A" if b["quant"] == "forall" else "E" for b in collapsed)
    return {
        "blocks": n,
        "alternations": max(0, n - 1),
        "signature": sig,
    }


def find_outermost_anchor_vars(
    prefix_blocks: list[dict], branches: list[dict]
) -> set[int]:
    """Find anchor variables b of defining PredVarU(id, TVar b) in branch premises
    that sit in the outermost Forall block (matching constr_gen_letrec / TermAbd.ml:79)."""
    collapsed = collapse_prefix_blocks(prefix_blocks)
    if not collapsed:
        return set()
    # Outermost Forall block is either block 0 or block 1 (after leading Exists stub var).
    outer_forall_vars: set[int] = set()
    for idx, blk in enumerate(collapsed):
        if blk["quant"] == "forall":
            if idx <= 1:
                outer_forall_vars = set(blk["vars"])
            break
    anchors: set[int] = set()
    for br in branches:
        for a in br["prem"]:
            if a["k"] == "pred_u" and a["arg"]["k"] == "var":
                v = a["arg"]["v"]
                if v in outer_forall_vars:
                    anchors.add(v)
    return anchors


def effective_jcaqp_prefix(
    prefix_blocks: list[dict],
    used_vars: set[int],
    anchor_vars: set[int],
) -> list[dict]:
    """Project prefix onto used_vars and place outermost bvs anchors in leading Exists."""
    moved: list[int] = []
    rest: list[dict] = []
    for blk in collapse_prefix_blocks(prefix_blocks):
        kept = []
        for v in blk["vars"]:
            if v not in used_vars:
                continue
            if v in anchor_vars and blk["quant"] == "forall":
                moved.append(v)
            else:
                kept.append(v)
        if kept:
            rest.append({"quant": blk["quant"], "vars": kept})
    if moved:
        rest = [{"quant": "exists", "vars": moved}] + rest
    return collapse_prefix_blocks(rest)


def connected_components_of_branches(branches: list[dict]) -> list[list[dict]]:
    """Partition counted positive branches into connected components by shared
    variables or shared predicate IDs."""
    n = len(branches)
    if n == 0:
        return []
    parent = list(range(n))

    def find(x: int) -> int:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(a: int, b: int) -> None:
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[rb] = ra

    owner: dict[tuple[str, int], int] = {}
    for idx, br in enumerate(branches):
        keys: set[tuple[str, int]] = set()
        for atom in br["prem"] + br["concl"]:
            for vid in atom_vars(atom):
                keys.add(("v", vid))
            if atom["k"] == "pred_u":
                keys.add(("pu", atom["id"]))
            elif atom["k"] == "pred_b":
                keys.add(("pb", atom["id"]))
        for key in keys:
            if key in owner:
                union(idx, owner[key])
            else:
                owner[key] = idx

    groups: dict[int, list[dict]] = defaultdict(list)
    for idx, br in enumerate(branches):
        groups[find(idx)].append(br)
    return [groups[k] for k in sorted(groups)]


def analyze_attempt(attempt: dict, declared_datatypes: set[str]) -> dict:
    """Compute all constraint-shape metrics for one first-attempt observation."""
    vars_list = attempt["vars"]
    raw_prefix = attempt["prefix"]
    raw_pm = prefix_metrics(raw_prefix)

    if attempt["normalize_error"] is not None or attempt["pre_simplify_branches"] is None:
        return {
            "normalize_error": attempt["normalize_error"],
            "raw_prefix": raw_pm,
            "effective_prefix": None,
            "branch_counts": None,
            "post_simplify_branch_count": attempt["post_simplify_branch_count"],
            "post_simplify_summary": attempt["post_simplify_summary"],
            "merged_by_simplify": None,
            "existential_var_degrees": [],
            "universal_var_degrees": [],
            "pred_u_degrees": [],
            "pred_b_degrees": [],
            "unknown_implication_counts": [],
            "postcond_implication_counts": [],
            "raw_prem_type_eq_depths": [],
            "unified_prem_term_depths": [],
            "unified_prem_index_depths": [],
            "prem_alien_branches": 0,
            "components": [],
        }

    branches = attempt["pre_simplify_branches"]
    classified = [(br, classify_branch(br)) for br in branches]
    counted_pos = [br for br, cls in classified if cls == "counted_positive"]
    non_empty = [br for br, cls in classified if cls != "empty_concl"]
    empty_concl_cnt = sum(1 for _, cls in classified if cls == "empty_concl")
    cfalse_cnt = sum(1 for _, cls in classified if cls == "cfalse")
    stub_cnt = sum(1 for _, cls in classified if cls == "stub")
    uncond_raw_cnt = sum(1 for br in counted_pos if len(br["prem"]) == 0)
    uncond_fo_cnt = sum(
        1
        for br in counted_pos
        if not any(a["k"] != "pred_u" for a in br["prem"])
    )

    # First-order variable incidence across all non-empty-conclusion branches
    # (and separately over counted_positive branches), including degree-0 binders.
    non_empty_branch_vars = [
        set().union(*(atom_vars(a) for a in br["prem"] + br["concl"]))
        if (br["prem"] or br["concl"])
        else set()
        for br in non_empty
    ]
    pos_branch_vars = [
        set().union(*(atom_vars(a) for a in br["prem"] + br["concl"]))
        if (br["prem"] or br["concl"])
        else set()
        for br in counted_pos
    ]
    ex_var_ids: list[int] = []
    uni_var_ids: list[int] = []
    for blk in raw_prefix:
        if blk["quant"] == "exists":
            ex_var_ids.extend(blk["vars"])
        else:
            uni_var_ids.extend(blk["vars"])

    ex_degrees_non_empty = [
        sum(1 for bvs in non_empty_branch_vars if vid in bvs) for vid in ex_var_ids
    ]
    uni_degrees_non_empty = [
        sum(1 for bvs in non_empty_branch_vars if vid in bvs) for vid in uni_var_ids
    ]
    ex_degrees_pos = [
        sum(1 for bvs in pos_branch_vars if vid in bvs) for vid in ex_var_ids
    ]

    # Predicate incidence (PredVarU and PredVarB) across non-empty-conclusion branches.
    pred_u_ids: set[int] = set()
    pred_b_ids: set[int] = set()
    for br in non_empty:
        for a in br["prem"] + br["concl"]:
            if a["k"] == "pred_u":
                pred_u_ids.add(a["id"])
            elif a["k"] == "pred_b":
                pred_b_ids.add(a["id"])

    pred_u_degrees = [
        sum(
            1
            for br in non_empty
            if any(a["k"] == "pred_u" and a["id"] == pid for a in br["prem"] + br["concl"])
        )
        for pid in sorted(pred_u_ids)
    ]
    pred_b_degrees = [
        sum(
            1
            for br in non_empty
            if any(a["k"] == "pred_b" and a["id"] == pid for a in br["prem"] + br["concl"])
        )
        for pid in sorted(pred_b_ids)
    ]

    # Definition / predicate-unknown grouping over counted_positive branches.
    prem_pred_u_owners: dict[int, list[dict]] = defaultdict(list)
    unowned_pos: list[dict] = []
    postcond_owners: dict[int, list[dict]] = defaultdict(list)
    for br in counted_pos:
        owners = sorted(
            {a["id"] for a in br["prem"] if a["k"] == "pred_u"}
        )
        if owners:
            for pid in owners:
                prem_pred_u_owners[pid].append(br)
        else:
            unowned_pos.append(br)
        for pid in sorted({a["id"] for a in br["concl"] if a["k"] == "pred_b"}):
            postcond_owners[pid].append(br)

    unknown_counts: list[dict] = []
    if prem_pred_u_owners:
        for pid, owned_brs in sorted(prem_pred_u_owners.items()):
            unknown_counts.append(
                {
                    "kind": "pred_u",
                    "pred_id": pid,
                    "implications": len(owned_brs),
                    "conditional_implications": sum(
                        1 for br in owned_brs if not is_unconditional_fo_branch(br)
                    ),
                    "type_premise_implications": sum(
                        1
                        for br in owned_brs
                        if any(
                            a["k"] == "eqty"
                            and a["lhs_sort"] == "type"
                            and a["rhs_sort"] == "type"
                            for a in br["prem"]
                        )
                    ),
                }
            )
    elif counted_pos:
        unknown_counts.append(
            {
                "kind": "first_order_item",
                "pred_id": None,
                "implications": len(counted_pos),
                "conditional_implications": sum(
                    1 for br in counted_pos if not is_unconditional_fo_branch(br)
                ),
                "type_premise_implications": sum(
                    1
                    for br in counted_pos
                    if any(
                        a["k"] == "eqty"
                        and a["lhs_sort"] == "type"
                        and a["rhs_sort"] == "type"
                        for a in br["prem"]
                    )
                ),
            }
        )
    postcond_counts = [
        {"kind": "pred_b", "pred_id": pid, "implications": len(brs)}
        for pid, brs in sorted(postcond_owners.items())
    ]

    # Premise depth metrics over counted_positive + cfalse (all non-empty branches).
    raw_prem_depths: list[int] = []
    unified_term_depths: list[int] = []
    unified_index_depths: list[int] = []
    prem_alien_branches = 0
    for br in non_empty:
        prem = br["prem"]
        if any(
            a["k"] == "alien_atom"
            or (a["k"] == "eqty" and (term_has_alien(a["lhs"]) or term_has_alien(a["rhs"])))
            for a in prem
        ):
            prem_alien_branches += 1
        type_eqs = [
            (a["lhs"], a["rhs"])
            for a in prem
            if a["k"] == "eqty" and a["lhs_sort"] == "type" and a["rhs_sort"] == "type"
        ]
        if type_eqs:
            raw_prem_depths.append(
                max(max(type_term_depth(l), type_term_depth(r)) for l, r in type_eqs)
            )
            mgu = unify_type_eqs(type_eqs)
            if mgu is not None:
                unified_term_depths.append(
                    max((type_term_depth(t) for t in mgu.values()), default=0)
                )
                idx_ds = []
                for t in mgu.values():
                    if t["k"] == "cons" and t["name"] != "Tuple" and t["args"]:
                        if (not declared_datatypes) or (t["name"] in declared_datatypes) or t["name"] in ("Integer", "Num"):
                            for arg in t["args"]:
                                idx_ds.append(type_term_depth(arg))
                if idx_ds:
                    unified_index_depths.append(max(idx_ds))

    # Effective JCAQP prefix over counted_positive branches.
    used_pos_vars: set[int] = set().union(*pos_branch_vars) if pos_branch_vars else set()
    anchors = find_outermost_anchor_vars(raw_prefix, counted_pos)
    eff_prefix_blocks = effective_jcaqp_prefix(raw_prefix, used_pos_vars, anchors)
    eff_pm = prefix_metrics(eff_prefix_blocks)

    post_cnt = attempt["post_simplify_branch_count"]
    merged_by_simplify = (
        len(branches) - post_cnt if post_cnt is not None else None
    )

    comps = connected_components_of_branches(counted_pos)

    return {
        "normalize_error": None,
        "raw_prefix": raw_pm,
        "effective_prefix": eff_pm,
        "anchor_var_ids": sorted(anchors),
        "branch_counts": {
            "total": len(branches),
            "non_empty_concl": len(non_empty),
            "counted_positive": len(counted_pos),
            "empty_concl": empty_concl_cnt,
            "cfalse": cfalse_cnt,
            "stubs": stub_cnt,
            "unconditional_raw": uncond_raw_cnt,
            "unconditional_fo": uncond_fo_cnt,
            "unowned_positive_when_pred_u": len(unowned_pos)
            if prem_pred_u_owners
            else 0,
        },
        "post_simplify_branch_count": post_cnt,
        "post_simplify_summary": attempt["post_simplify_summary"],
        "merged_by_simplify": merged_by_simplify,
        "existential_var_degrees": ex_degrees_non_empty,
        "existential_var_degrees_pos": ex_degrees_pos,
        "universal_var_degrees": uni_degrees_non_empty,
        "pred_u_degrees": pred_u_degrees,
        "pred_b_degrees": pred_b_degrees,
        "unknown_implication_counts": unknown_counts,
        "postcond_implication_counts": postcond_counts,
        "raw_prem_type_eq_depths": raw_prem_depths,
        "unified_prem_term_depths": unified_term_depths,
        "unified_prem_index_depths": unified_index_depths,
        "prem_alien_branches": prem_alien_branches,
        "components": comps,
        "vars_count": len(vars_list),
    }


# ---------------------------------------------------------------------------
# E2 one-implication export builder (shared term DAG + eligibility validator)
# ---------------------------------------------------------------------------


def omitted_stubs(attempt: dict) -> list[dict]:
    """Keep the evidence that disappears when the term DAG drops stub branches."""
    stubs = []
    non_stub_vars: set[int] = set()
    for br in attempt["pre_simplify_branches"]:
        if classify_branch(br) == "stub":
            stubs.append(br)
        else:
            for atom in br["prem"] + br["concl"]:
                non_stub_vars.update(atom_vars(atom))

    quant = {v: b["quant"] for b in attempt["prefix"] for v in b["vars"]}
    summaries = []
    for br in stubs:
        atom = br["concl"][0]
        arg = atom["arg"]
        vid = arg["v"] if arg["k"] == "var" else None
        summaries.append({
            "branch_index": br["index"],
            "pred_u_id": atom["id"],
            "arg_kind": arg["k"],
            "var_id": vid,
            "quant": quant.get(vid),
            "fresh_outside_stubs": vid not in non_stub_vars if vid is not None else None,
        })
    return summaries


def build_e2_record(
    *,
    program: str,
    tier: str,
    item: dict,
    attempt: dict,
    attempt_analysis: dict,
    decls: dict | None,
    branch: dict,
    scope: str,
    corpus_rev: str,
    shape_branches: list[dict] | None = None,
    negative_branches: list[dict] | None = None,
    empty_conclusion_branches: list[dict] | None = None,
) -> dict:
    """Build one versioned E2 JSONL record with shared term DAG, canonical
    local variable IDs, ranked signature, preserved auxiliary branch boundaries,
    and explicit eligibility verdict."""
    if scope not in ("definition", "component", "one_conditional_with_shape"):
        raise ValueError(f"invalid E2 scope {scope!r}")

    shape_branches = list(shape_branches or [])
    negative_branches = list(negative_branches or [])
    empty_conclusion_branches = list(empty_conclusion_branches or [])
    if scope == "definition":
        rec_id = f"{program}::item{item['ordinal']}:{item['name']}::def"
    elif scope == "one_conditional_with_shape":
        rec_id = f"{program}::item{item['ordinal']}:{item['name']}::cond{branch['index']}"
    else:
        rec_id = f"{program}::item{item['ordinal']}:{item['name']}::comp{branch['index']}"

    all_vars = {v["id"]: v for v in attempt["vars"]}
    raw_prefix = attempt["prefix"]
    anchors = set(attempt_analysis["anchor_var_ids"])
    all_atoms_in_record = list(branch["prem"]) + list(branch["concl"])
    for aux_br in shape_branches + negative_branches + empty_conclusion_branches:
        all_atoms_in_record.extend(aux_br["prem"])
        all_atoms_in_record.extend(aux_br["concl"])
    used_var_ids = (
        set().union(*(atom_vars(a) for a in all_atoms_in_record))
        if all_atoms_in_record
        else set()
    )

    # Map every occurring variable to a canonical 0-based local ID in prefix order.
    bound_in_prefix: dict[int, str] = {}
    prefix_ordered_orig: list[int] = []
    seen_orig: set[int] = set()
    for blk in raw_prefix:
        for vid in blk["vars"]:
            if vid in bound_in_prefix:
                continue
            bound_in_prefix[vid] = blk["quant"]
            if vid in used_var_ids:
                prefix_ordered_orig.append(vid)
                seen_orig.add(vid)

    unbound_orig = sorted(used_var_ids - seen_orig)
    ordered_orig = prefix_ordered_orig + unbound_orig
    orig_to_local = {orig: idx for idx, orig in enumerate(ordered_orig)}

    local_vars = []
    for orig in ordered_orig:
        info = all_vars[orig]
        local_vars.append(
            {
                "id": orig_to_local[orig],
                "orig_id": orig,
                "kind": info["kind"],
                "raw": info["raw"],
                "sort": info["sort"],
                "label": info["label"],
                "quant": bound_in_prefix.get(orig, "unbound"),
                "is_outer_anchor": orig in anchors,
            }
        )

    # Full prefix (with orig IDs) and projected prefixes (with local IDs).
    instance_prefix_raw = collapse_prefix_blocks(
        [
            {
                "quant": blk["quant"],
                "vars": [orig_to_local[v] for v in blk["vars"] if v in orig_to_local],
            }
            for blk in raw_prefix
        ]
    )
    eff_prefix_orig = effective_jcaqp_prefix(raw_prefix, used_var_ids, anchors)
    instance_prefix_effective = collapse_prefix_blocks(
        [
            {
                "quant": blk["quant"],
                "vars": [orig_to_local[v] for v in blk["vars"] if v in orig_to_local],
            }
            for blk in eff_prefix_orig
        ]
    )

    # Ranked signature: declared datatypes + builtins + Fun/2 + observed Tuple/k + Extype.
    sym_table: dict[tuple[str, int], dict] = {}
    inconsistent_arities: list[str] = []

    def register_symbol(name: str, arity: int, kind: str) -> int:
        # Check for rank inconsistency across distinct arities for non-Tuple symbols.
        if kind != "tuple":
            for (existing_name, existing_arity) in sym_table:
                if existing_name == name and existing_arity != arity:
                    inconsistent_arities.append(
                        f"{name}:{existing_arity} vs {arity}"
                    )
        key = (name, arity)
        if key not in sym_table:
            sym_table[key] = {
                "id": len(sym_table),
                "symbol": name,
                "arity": arity,
                "kind": kind,
            }
        return sym_table[key]["id"]

    # Always include built-ins and arrow, then program-declared datatypes.
    for bname, barity in BUILTIN_TYPES:
        register_symbol(bname, barity, "builtin")
    register_symbol("->", 2, "fun")
    if decls is not None:
        for dt in decls["datatypes"]:
            if not dt["is_extype"]:
                register_symbol(dt["name"], len(dt["sorts"]), "datatype")

    # Deduplicated bottom-up shared term DAG.
    nodes: list[dict] = []
    node_intern: dict[tuple, int] = {}

    def intern_term(t: dict) -> int:
        k = t["k"]
        if k == "var":
            lv = orig_to_local[t["v"]]
            key = ("var", lv)
            if key not in node_intern:
                nid = len(nodes)
                node_intern[key] = nid
                nodes.append({"id": nid, "k": "var", "var": lv})
            return node_intern[key]
        if k == "fun":
            d_id = intern_term(t["dom"])
            c_id = intern_term(t["cod"])
            sid = register_symbol("->", 2, "fun")
            key = ("app", sid, (d_id, c_id))
            if key not in node_intern:
                nid = len(nodes)
                node_intern[key] = nid
                nodes.append({"id": nid, "k": "app", "symbol": sid, "args": [d_id, c_id]})
            return node_intern[key]
        if k == "cons":
            arg_ids = tuple(intern_term(a) for a in t["args"])
            name = t["name"]
            if name == "Tuple":
                sym_name = f"Tuple/{len(arg_ids)}"
                sid = register_symbol(sym_name, len(arg_ids), "tuple")
            else:
                kind = (
                    "builtin"
                    if any(b == name for b, _ in BUILTIN_TYPES)
                    else "datatype"
                )
                sid = register_symbol(name, len(arg_ids), kind)
            key = ("app", sid, arg_ids)
            if key not in node_intern:
                nid = len(nodes)
                node_intern[key] = nid
                nodes.append(
                    {"id": nid, "k": "app", "symbol": sid, "args": list(arg_ids)}
                )
            return node_intern[key]
        if k == "extype":
            arg_ids = tuple(intern_term(a) for a in t["args"])
            sid = register_symbol(f"Extype_{t['id']}", len(arg_ids), "extype")
            key = ("app", sid, arg_ids)
            if key not in node_intern:
                nid = len(nodes)
                node_intern[key] = nid
                nodes.append(
                    {"id": nid, "k": "app", "symbol": sid, "args": list(arg_ids)}
                )
            return node_intern[key]
        if k == "alien":
            lvs = tuple(sorted(orig_to_local[v] for v in t["vars"]))
            key = ("alien", t["sort"], t["text"], lvs)
            if key not in node_intern:
                nid = len(nodes)
                node_intern[key] = nid
                nodes.append(
                    {
                        "id": nid,
                        "k": "alien",
                        "sort": t["sort"],
                        "vars": list(lvs),
                        "text": t["text"],
                    }
                )
            return node_intern[key]
        raise ValueError(f"unknown term kind {k!r}")

    def remap_non_eq_atom(a: dict) -> dict:
        """Remap all nested terms and variables in a non-equation atom into the
        instance-local node/variable namespace."""
        k = a["k"]
        if k == "cfalse":
            return {"k": "cfalse"}
        if k == "pred_u":
            return {"k": "pred_u", "id": a["id"], "arg": intern_term(a["arg"])}
        if k == "pred_b":
            return {
                "k": "pred_b",
                "id": a["id"],
                "arg": intern_term(a["arg"]),
                "param": intern_term(a["param"]),
            }
        if k == "notex":
            return {"k": "notex", "arg": intern_term(a["arg"])}
        if k == "rettype":
            return {
                "k": "rettype",
                "lhs": intern_term(a["lhs"]),
                "rhs": intern_term(a["rhs"]),
            }
        if k == "alien_atom":
            return {
                "k": "alien_atom",
                "sort": a["sort"],
                "vars": sorted(orig_to_local[v] for v in a["vars"]),
                "text": a["text"],
            }
        raise ValueError(f"unknown non-equation atom kind {k!r}")

    def split_atoms(atoms: list[dict]) -> tuple[list[dict], list[dict], list[dict]]:
        eqs = []
        raw_non_eqs = []
        remapped_non_eqs = []
        for a in atoms:
            if a["k"] == "eqty":
                eqs.append(
                    {
                        "lhs": intern_term(a["lhs"]),
                        "rhs": intern_term(a["rhs"]),
                        "lhs_sort": a["lhs_sort"],
                        "rhs_sort": a["rhs_sort"],
                    }
                )
            else:
                raw_non_eqs.append(a)
                remapped_non_eqs.append(remap_non_eq_atom(a))
        return eqs, raw_non_eqs, remapped_non_eqs

    def export_aux_branch(aux_br: dict) -> tuple[dict, list[dict], list[dict], list[dict]]:
        p_eqs, p_raw, p_non = split_atoms(aux_br["prem"])
        c_eqs, c_raw, c_non = split_atoms(aux_br["concl"])
        obj = {
            "branch_index": aux_br["index"],
            "premise_equations": p_eqs,
            "conclusion_equations": c_eqs,
            "non_equation_atoms": {
                "prem": p_non,
                "concl": c_non,
            },
        }
        return obj, p_eqs + c_eqs, p_raw, c_raw

    prem_eqs, prem_raw_non_eqs, prem_non_eqs = split_atoms(branch["prem"])
    concl_eqs, concl_raw_non_eqs, concl_non_eqs = split_atoms(branch["concl"])

    all_retained_eqs: list[dict] = list(prem_eqs) + list(concl_eqs)
    all_retained_prem_raw: list[dict] = list(prem_raw_non_eqs)
    all_retained_concl_raw: list[dict] = list(concl_raw_non_eqs)

    exported_shape_branches: list[dict] = []
    for sbr in shape_branches:
        obj, eqs, p_raw, c_raw = export_aux_branch(sbr)
        exported_shape_branches.append(obj)
        all_retained_eqs.extend(eqs)
        all_retained_prem_raw.extend(p_raw)
        all_retained_concl_raw.extend(c_raw)

    exported_negative_branches: list[dict] = []
    for nbr in negative_branches:
        obj, eqs, p_raw, c_raw = export_aux_branch(nbr)
        exported_negative_branches.append(obj)
        all_retained_eqs.extend(eqs)
        all_retained_prem_raw.extend(p_raw)
        all_retained_concl_raw.extend(c_raw)

    exported_empty_concl_branches: list[dict] = []
    for ebr in empty_conclusion_branches:
        obj, eqs, p_raw, c_raw = export_aux_branch(ebr)
        exported_empty_concl_branches.append(obj)
        all_retained_eqs.extend(eqs)
        all_retained_prem_raw.extend(p_raw)
        all_retained_concl_raw.extend(c_raw)

    # Eligibility check against def:jcaqp / prop:certificate / lean/JCA/Decision.
    # Applies uniformly across the main branch and all retained auxiliary branches.
    reasons_strict: list[str] = []
    reasons_anchor: list[str] = []

    def add_both(reason: str) -> None:
        if reason not in reasons_strict:
            reasons_strict.append(reason)
        if reason not in reasons_anchor:
            reasons_anchor.append(reason)

    def add_strict_only(reason: str) -> None:
        if reason not in reasons_strict:
            reasons_strict.append(reason)

    if scope == "one_conditional_with_shape":
        add_both("unconditional_shape_branch")

    if unbound_orig:
        add_both("unbound_variable")
    if inconsistent_arities:
        add_both("inconsistent_symbol_arity")

    signature_list = list(sym_table.values())
    has_nullary = any(s["arity"] == 0 for s in signature_list)
    if not has_nullary:
        add_both("no_nullary_constant")

    if any(v["sort"] != "type" for v in local_vars):
        add_both("non_type_sort_vars")
    if any(n["k"] == "alien" for n in nodes):
        add_both("alien_subterm")
    if any(
        e["lhs_sort"] != "type" or e["rhs_sort"] != "type"
        for e in all_retained_eqs
    ):
        add_both("non_type_equality")
    if any(s["kind"] == "extype" for s in signature_list) or attempt["new_ex_types"]:
        add_both("package_or_extype_obligation")

    bc = attempt_analysis["branch_counts"]
    if scope in ("definition", "one_conditional_with_shape"):
        if bc["cfalse"] > 0:
            add_both("negative_cfalse_branch")
        if bc["empty_concl"] > 0:
            add_both("empty_conclusion_branch")

    # Classify non-equation atoms uniformly across all retained branches.
    prem_pred_u_atoms = [a for a in prem_raw_non_eqs if a["k"] == "pred_u"]
    for a in all_retained_prem_raw:
        k = a["k"]
        if k == "alien_atom":
            add_both("alien_atom")
        elif k == "pred_b":
            add_both("postcond_predvarb")
        elif k == "notex":
            add_both("notex_atom")
        elif k == "rettype":
            add_both("rettype_atom")
        elif k == "cfalse":
            add_both("negative_cfalse_branch")
        elif k == "pred_u":
            add_strict_only("premise_predvaru_anchor")
            is_outer = a["arg"]["k"] == "var" and a["arg"]["v"] in anchors
            if not is_outer:
                add_both("inner_or_non_var_predvaru")

    if len(prem_pred_u_atoms) > 1:
        add_both("multiple_premise_predvaru")

    for a in all_retained_concl_raw:
        k = a["k"]
        if k == "alien_atom":
            add_both("alien_atom")
        elif k == "pred_u":
            add_both("recursive_or_so_pred_concl")
        elif k == "pred_b":
            add_both("postcond_predvarb")
        elif k == "notex":
            add_both("notex_atom")
        elif k == "rettype":
            add_both("rettype_atom")
        elif k == "cfalse":
            add_both("negative_cfalse_branch")

    if not reasons_strict:
        eligibility = (
            "eligible_direct_strict"
            if scope == "definition"
            else "eligible_component_strict"
        )
    elif not reasons_anchor:
        eligibility = (
            "eligible_after_anchor_strip"
            if scope == "definition"
            else "eligible_component_after_anchor_strip"
        )
    else:
        eligibility = "requires_translation"

    return {
        "e2_schema_version": 2,
        "corpus_rev": corpus_rev,
        "id": rec_id,
        "program": program,
        "tier": tier,
        "item_ordinal": item["ordinal"],
        "item_name": item["name"],
        "item_kind": item["kind"],
        "loc": item["loc"],
        "scope": scope,
        "standalone_typability_not_implied": scope == "component",
        "parent_branch_indices": [branch["index"]],
        "unconditional_shape_branch_indices": [s["index"] for s in shape_branches],
        "negative_branch_indices": [n["index"] for n in negative_branches],
        "empty_conclusion_branch_indices": [e["index"] for e in empty_conclusion_branches],
        "parent_branch_counts": bc,
        "omitted_stubs": omitted_stubs(attempt),
        "item_has_written": bool(item.get("has_written", False)),
        "item_has_rigid_written": bool(item.get("has_rigid_written", False)),
        "solver_has_written_arg": bool(attempt["has_written_contract"]),
        "vars": local_vars,
        "full_prefix_blocks": raw_prefix,
        "instance_prefix_raw": instance_prefix_raw,
        "instance_prefix_effective": instance_prefix_effective,
        "prefix_metrics_raw": prefix_metrics(instance_prefix_raw),
        "prefix_metrics_effective": prefix_metrics(instance_prefix_effective),
        "signature": signature_list,
        "has_nullary_constant": has_nullary,
        "term_graph": nodes,
        "premise_equations": prem_eqs,
        "conclusion_equations": concl_eqs,
        "non_equation_atoms": {
            "prem": prem_non_eqs,
            "concl": concl_non_eqs,
        },
        "unconditional_shape_branches": exported_shape_branches,
        "negative_branches": exported_negative_branches,
        "empty_conclusion_branches": exported_empty_concl_branches,
        "eligibility": eligibility,
        "unsupported_reasons_strict": reasons_strict,
        "unsupported_reasons_after_anchor_strip": reasons_anchor,
    }


def validate_e2_record(rec: dict) -> list[str]:
    """Fail-closed structural validator for an exported E2 record."""
    errors: list[str] = []
    nodes = rec["term_graph"]
    n_nodes = len(nodes)
    n_vars = len(rec["vars"])
    syms = {s["id"]: s for s in rec["signature"]}

    if not any(s["arity"] == 0 for s in rec["signature"]):
        if rec["eligibility"] != "requires_translation":
            errors.append("eligible record lacks nullary constant")

    # Verify node indexing, variable bounds, symbol arities, and acyclicity.
    seen_ids = set()
    for idx, node in enumerate(nodes):
        if node["id"] != idx:
            errors.append(f"node id mismatch at index {idx}: {node['id']}")
        seen_ids.add(node["id"])
        k = node["k"]
        if k == "var":
            if not (0 <= node["var"] < n_vars):
                errors.append(f"node {idx}: dangling var {node['var']}")
        elif k == "app":
            sid = node["symbol"]
            if sid not in syms:
                errors.append(f"node {idx}: unknown symbol {sid}")
            elif len(node["args"]) != syms[sid]["arity"]:
                errors.append(
                    f"node {idx}: arity mismatch for {syms[sid]['symbol']}"
                )
            for child in node["args"]:
                if not (0 <= child < n_nodes):
                    errors.append(f"node {idx}: dangling child {child}")
                elif child >= idx:
                    errors.append(f"node {idx}: non-topological/cyclic edge to {child}")
        elif k == "alien":
            for v in node["vars"]:
                if not (0 <= v < n_vars):
                    errors.append(f"node {idx}: dangling alien var {v}")

    # Verify equation endpoints and remapped non-equation atoms.
    for side_name in ("premise_equations", "conclusion_equations"):
        for eq in rec.get(side_name, []):
            if not (0 <= eq["lhs"] < n_nodes) or not (0 <= eq["rhs"] < n_nodes):
                errors.append(f"{side_name}: dangling endpoint {eq}")

    def check_non_eq_atom(where: str, a: dict) -> None:
        k = a["k"]
        if k == "cfalse":
            return
        if k in ("pred_u", "notex"):
            if not isinstance(a["arg"], int) or not (0 <= a["arg"] < n_nodes):
                errors.append(f"{where}: dangling node {a}")
        elif k == "pred_b":
            if (
                not isinstance(a["arg"], int)
                or not (0 <= a["arg"] < n_nodes)
                or not isinstance(a["param"], int)
                or not (0 <= a["param"] < n_nodes)
            ):
                errors.append(f"{where}: dangling pred_b node {a}")
        elif k == "rettype":
            if (
                not isinstance(a["lhs"], int)
                or not (0 <= a["lhs"] < n_nodes)
                or not isinstance(a["rhs"], int)
                or not (0 <= a["rhs"] < n_nodes)
            ):
                errors.append(f"{where}: dangling rettype node {a}")
        elif k == "alien_atom":
            for v in a["vars"]:
                if not isinstance(v, int) or not (0 <= v < n_vars):
                    errors.append(f"{where}: dangling alien_atom var {a}")
        else:
            errors.append(f"{where}: unknown non-equation atom kind {k!r}")

    for bucket, atoms in rec.get("non_equation_atoms", {}).items():
        for a in atoms:
            check_non_eq_atom(f"non_equation_atoms.{bucket}", a)

    for field_name in (
        "unconditional_shape_branches",
        "negative_branches",
        "empty_conclusion_branches",
    ):
        for idx, abr in enumerate(rec.get(field_name, [])):
            for side_name in ("premise_equations", "conclusion_equations"):
                for eq in abr.get(side_name, []):
                    if not (0 <= eq["lhs"] < n_nodes) or not (0 <= eq["rhs"] < n_nodes):
                        errors.append(
                            f"{field_name}[{idx}].{side_name}: dangling endpoint {eq}"
                        )
            for bucket, atoms in abr.get("non_equation_atoms", {}).items():
                for a in atoms:
                    check_non_eq_atom(f"{field_name}[{idx}].{bucket}", a)

    # Verify prefix binders reference valid local vars and no eligible record has unbound vars.
    bound_seen: set[int] = set()
    for blk in rec["instance_prefix_raw"]:
        for v in blk["vars"]:
            if not (0 <= v < n_vars):
                errors.append(f"prefix: dangling var {v}")
            if v in bound_seen:
                errors.append(f"prefix: duplicate binder {v}")
            bound_seen.add(v)
    if rec["eligibility"].startswith("eligible") and len(bound_seen) != n_vars:
        errors.append("eligible record has unbound variables")

    return errors


# ---------------------------------------------------------------------------
# Subprocess execution & compiler parity check
# ---------------------------------------------------------------------------


def classify_compiler_run(status: int | None, out: str, gadti_text: str | None) -> dict:
    """Classify one Main.exe or ShapeProbe.exe run using evaluate.py's predicates."""
    if status is None:
        return {
            "exit_code": None,
            "outcome": "timeout",
            "checker_verdict": None,
            "rejection_kind": None,
            "has_gadti": gadti_text is not None,
        }
    if status == 0:
        return {
            "exit_code": 0,
            "outcome": "accepted",
            "checker_verdict": "accepted",
            "rejection_kind": None,
            "has_gadti": gadti_text is not None,
        }
    headline, chk_verdict = evaluate.checker_failure(out)
    if headline is not None:
        return {
            "exit_code": status,
            "outcome": f"checker_{chk_verdict or 'error'}",
            "checker_verdict": chk_verdict or "error",
            "rejection_kind": None,
            "has_gadti": gadti_text is not None,
        }
    rej = evaluate.classify_rejection(out)
    return {
        "exit_code": status,
        "outcome": rej,
        "checker_verdict": None,
        "rejection_kind": rej,
        "has_gadti": gadti_text is not None,
    }


def run_one_program(
    row: dict,
    *,
    probe_bin: Path,
    main_bin: Path | None,
    timeout_s: int,
    check_timeout_ms: int,
    check_parity: bool,
) -> dict:
    """Run ShapeProbe (and optionally Main.exe for parity) in an isolated temp dir."""
    name = row["program"]
    gadt_bytes = row["gadt_path"].read_bytes()
    gadt_sha256 = hashlib.sha256(gadt_bytes).hexdigest()
    eval_args = SimpleNamespace(check_timeout=check_timeout_ms)

    with tempfile.TemporaryDirectory(prefix=f"e1_{name}_") as td:
        work = Path(td)
        probe_dir = work / "probe"
        probe_dir.mkdir()
        probe_gadt = probe_dir / f"{name}.gadt"
        probe_gadt.write_bytes(gadt_bytes)
        shape_out = probe_dir / f"{name}.shape.json"

        probe_cmd = evaluate.checked_invargent_cmd(
            str(probe_bin),
            [],
            row["flags"],
            str(probe_gadt),
            eval_args,
            trailing_flags=["-shape_out", str(shape_out)],
        )
        p_status, p_out, p_err, _ = evaluate.run_split(
            probe_cmd, timeout=timeout_s, cwd=str(probe_dir)
        )
        p_joined = evaluate.join_output(p_out, p_err)
        probe_gadti_path = probe_dir / f"{name}.gadti"
        probe_gadti = (
            probe_gadti_path.read_text(encoding="utf-8")
            if probe_gadti_path.is_file()
            else None
        )
        probe_cls = classify_compiler_run(p_status, p_joined, probe_gadti)

        shape_data = (
            json.loads(shape_out.read_text(encoding="utf-8"))
            if shape_out.is_file()
            else None
        )

        parity = None
        if check_parity:
            if main_bin is None:
                raise ValueError("check_parity=True requires main_bin")
            main_dir = work / "main"
            main_dir.mkdir()
            main_gadt = main_dir / f"{name}.gadt"
            main_gadt.write_bytes(gadt_bytes)
            main_cmd = evaluate.checked_invargent_cmd(
                str(main_bin),
                [],
                row["flags"],
                str(main_gadt),
                eval_args,
            )
            m_status, m_out, m_err, _ = evaluate.run_split(
                main_cmd, timeout=timeout_s, cwd=str(main_dir)
            )
            m_joined = evaluate.join_output(m_out, m_err)
            main_gadti_path = main_dir / f"{name}.gadti"
            main_gadti = (
                main_gadti_path.read_text(encoding="utf-8")
                if main_gadti_path.is_file()
                else None
            )
            main_cls = classify_compiler_run(m_status, m_joined, main_gadti)

            gadti_exact = probe_gadti == main_gadti
            gadti_tokens_match = (
                evaluate.signature_tokens(probe_gadti)
                == evaluate.signature_tokens(main_gadti)
                if (probe_gadti is not None and main_gadti is not None)
                else (probe_gadti is None and main_gadti is None)
            )
            if probe_cls["outcome"] == "timeout" or main_cls["outcome"] == "timeout":
                parity_status = (
                    "both_timeout"
                    if probe_cls["outcome"] == main_cls["outcome"]
                    else "timeout_mismatch"
                )
            elif (
                probe_cls["exit_code"] == main_cls["exit_code"]
                and probe_cls["outcome"] == main_cls["outcome"]
                and probe_cls["checker_verdict"] == main_cls["checker_verdict"]
                and probe_cls["rejection_kind"] == main_cls["rejection_kind"]
                and gadti_exact
            ):
                parity_status = "exact_match"
            elif (
                probe_cls["exit_code"] == main_cls["exit_code"]
                and probe_cls["outcome"] == main_cls["outcome"]
                and gadti_tokens_match
            ):
                parity_status = "token_match_only"
            else:
                parity_status = "mismatch"

            parity = {
                "status": parity_status,
                "main": main_cls,
                "probe": probe_cls,
                "gadti_exact_match": gadti_exact,
                "gadti_tokens_match": gadti_tokens_match,
            }

    return {
        "program": name,
        "tier": row["tier"],
        "flags": row["flags_raw"],
        "tags": row["tags"],
        "fixture_sha256": gadt_sha256,
        "probe_run": probe_cls,
        "parity": parity,
        "shape": shape_data,
    }


def summarize_program_result(run_rec: dict, *, corpus_rev: str) -> tuple[dict, list[dict], dict]:
    """Produce (csv_row, e2_records, rich_program_summary) from one run_one_program output."""
    name = run_rec["program"]
    tier = run_rec["tier"]
    shape = run_rec["shape"]
    probe_cls = run_rec["probe_run"]
    parity = run_rec["parity"]

    if shape is None:
        extraction_status = (
            "timeout_no_output" if probe_cls["outcome"] == "timeout" else "probe_no_output"
        )
        decl_summary = analyze_declarations(None)
        csv_row = {
            "program": name,
            "tier": tier,
            "flags": run_rec["flags"],
            "compiler_outcome": probe_cls["outcome"],
            "parity_status": parity["status"] if parity else "not_run",
            "extraction_status": extraction_status,
            "named_constructors": 0,
            "multi_index_constructors": 0,
            "constructors_shared_any": 0,
            "constructors_shared_type": 0,
            "constructors_compound_shared_type": 0,
            "max_constructor_type_index_depth": "",
            "items_total": 0,
            "items_committed": 0,
            "items_failed": 0,
            "items_skipped": 0,
            "items_direct_proposer": 0,
            "items_observed_solver": 0,
            "items_normalize_failed": 0,
            "max_implications_per_unknown": "",
            "max_existential_var_degree": "",
            "max_raw_prem_type_depth": "",
            "max_unified_prem_term_depth": "",
            "max_unified_prem_index_depth": "",
            "max_raw_prefix_blocks": "",
            "max_raw_prefix_alternations": "",
            "max_eff_prefix_blocks": "",
            "max_eff_prefix_alternations": "",
            "e2_def_exports": 0,
            "e2_cond_shape_exports": 0,
            "e2_comp_exports": 0,
            "e2_eligible_strict": 0,
            "e2_eligible_anchor_strip": 0,
            "fixture_sha256": run_rec["fixture_sha256"],
        }
        return csv_row, [], {
            "program": name,
            "extraction_status": extraction_status,
            "decl_summary": decl_summary,
            "item_analyses": [],
        }

    decls = shape["declarations"]
    decl_summary = analyze_declarations(decls)
    declared_dts = (
        {d["name"] for d in decls["datatypes"] if not d["is_extype"]}
        if decls is not None
        else set()
    )

    items = shape["items"]
    items_committed = sum(1 for it in items if it["status"] == "committed")
    items_failed = sum(1 for it in items if it["status"] == "failed")
    items_skipped = sum(1 for it in items if it["status"] == "skipped")
    items_in_progress = sum(1 for it in items if it["status"] == "in_progress")
    items_direct = sum(1 for it in items if it["direct_proposer"])

    item_analyses = []
    e2_records = []

    all_unk_impls: list[int] = []
    all_ex_degs: list[int] = []
    all_raw_prem_d: list[int] = []
    all_uni_term_d: list[int] = []
    all_uni_idx_d: list[int] = []
    all_raw_blk: list[int] = []
    all_raw_alt: list[int] = []
    all_eff_blk: list[int] = []
    all_eff_alt: list[int] = []
    items_observed_solver = 0
    items_norm_failed = 0

    for it in items:
        fa = it["first_attempt"]
        if fa is None:
            continue
        items_observed_solver += 1
        ana = analyze_attempt(fa, declared_dts)
        item_analyses.append(
            {
                "ordinal": it["ordinal"],
                "name": it["name"],
                "kind": it["kind"],
                "status": it["status"],
                "ordinary_attempt_count": it["ordinary_attempt_count"],
                "diagnostic_attempt_count": it["diagnostic_attempt_count"],
                "analysis": ana,
            }
        )
        all_raw_blk.append(ana["raw_prefix"]["blocks"])
        all_raw_alt.append(ana["raw_prefix"]["alternations"])
        if ana["normalize_error"] is not None:
            items_norm_failed += 1
            continue
        all_eff_blk.append(ana["effective_prefix"]["blocks"])
        all_eff_alt.append(ana["effective_prefix"]["alternations"])
        all_unk_impls.extend(u["implications"] for u in ana["unknown_implication_counts"])
        all_ex_degs.extend(ana["existential_var_degrees"])
        all_raw_prem_d.extend(ana["raw_prem_type_eq_depths"])
        all_uni_term_d.extend(ana["unified_prem_term_depths"])
        all_uni_idx_d.extend(ana["unified_prem_index_depths"])

        bc = ana["branch_counts"]
        counted_pos = [
            br
            for br in fa["pre_simplify_branches"]
            if classify_branch(br) == "counted_positive"
        ]
        neg_brs = [
            br
            for br in fa["pre_simplify_branches"]
            if classify_branch(br) == "cfalse"
        ]
        empty_concl_brs = [
            br
            for br in fa["pre_simplify_branches"]
            if classify_branch(br) == "empty_concl"
        ]
        if bc["counted_positive"] == 1:
            rec = build_e2_record(
                program=name,
                tier=tier,
                item=it,
                attempt=fa,
                attempt_analysis=ana,
                decls=decls,
                branch=counted_pos[0],
                scope="definition",
                corpus_rev=corpus_rev,
                negative_branches=neg_brs,
                empty_conclusion_branches=empty_concl_brs,
            )
            errs = validate_e2_record(rec)
            if errs:
                raise RuntimeError(f"E2 validation error in {rec['id']}: {errs}")
            e2_records.append(rec)
        elif bc["counted_positive"] > 1:
            cond_brs = [br for br in counted_pos if not is_unconditional_fo_branch(br)]
            shape_brs = [br for br in counted_pos if is_unconditional_fo_branch(br)]
            if len(cond_brs) == 1 and shape_brs:
                rec = build_e2_record(
                    program=name,
                    tier=tier,
                    item=it,
                    attempt=fa,
                    attempt_analysis=ana,
                    decls=decls,
                    branch=cond_brs[0],
                    scope="one_conditional_with_shape",
                    corpus_rev=corpus_rev,
                    shape_branches=shape_brs,
                    negative_branches=neg_brs,
                    empty_conclusion_branches=empty_concl_brs,
                )
                errs = validate_e2_record(rec)
                if errs:
                    raise RuntimeError(f"E2 validation error in {rec['id']}: {errs}")
                e2_records.append(rec)
            for comp in ana["components"]:
                if len(comp) == 1:
                    rec = build_e2_record(
                        program=name,
                        tier=tier,
                        item=it,
                        attempt=fa,
                        attempt_analysis=ana,
                        decls=decls,
                        branch=comp[0],
                        scope="component",
                        corpus_rev=corpus_rev,
                    )
                    errs = validate_e2_record(rec)
                    if errs:
                        raise RuntimeError(f"E2 validation error in {rec['id']}: {errs}")
                    e2_records.append(rec)

    if probe_cls["outcome"] == "parse_error":
        extraction_status = "parse_error"
    elif probe_cls["outcome"] == "timeout":
        extraction_status = (
            "partial_timeout" if items_observed_solver > 0 else "timeout"
        )
    elif probe_cls["outcome"] == "value_restriction":
        extraction_status = (
            "post_solve_value_restriction"
            if items_observed_solver > 0
            else "pre_inference_value_restriction"
        )
    elif items_failed > 0 or items_skipped > 0 or items_in_progress > 0:
        extraction_status = (
            "partial_infer_failed"
            if items_observed_solver > 0
            else "infer_failed_no_solver"
        )
    elif probe_cls["outcome"].startswith("checker_"):
        extraction_status = f"complete_{probe_cls['outcome']}"
    else:
        extraction_status = "complete"

    e2_def = sum(1 for r in e2_records if r["scope"] == "definition")
    e2_cond = sum(
        1 for r in e2_records if r["scope"] == "one_conditional_with_shape"
    )
    e2_comp = sum(1 for r in e2_records if r["scope"] == "component")
    e2_strict = sum(1 for r in e2_records if r["eligibility"] == "eligible_direct_strict")
    e2_anchor = sum(
        1 for r in e2_records if r["eligibility"] == "eligible_after_anchor_strip"
    )

    csv_row = {
        "program": name,
        "tier": tier,
        "flags": run_rec["flags"],
        "compiler_outcome": probe_cls["outcome"],
        "parity_status": parity["status"] if parity else "not_run",
        "extraction_status": extraction_status,
        "named_constructors": decl_summary["named_constructors"],
        "multi_index_constructors": decl_summary["multi_index_constructors"],
        "constructors_shared_any": decl_summary["constructors_with_shared_var_any"],
        "constructors_shared_type": decl_summary["constructors_with_shared_type_var"],
        "constructors_compound_shared_type": decl_summary[
            "constructors_with_compound_shared_type_var"
        ],
        "max_constructor_type_index_depth": (
            ""
            if decl_summary["max_constructor_type_index_depth"] is None
            else decl_summary["max_constructor_type_index_depth"]
        ),
        "items_total": len(items),
        "items_committed": items_committed,
        "items_failed": items_failed,
        "items_skipped": items_skipped + items_in_progress,
        "items_direct_proposer": items_direct,
        "items_observed_solver": items_observed_solver,
        "items_normalize_failed": items_norm_failed,
        "max_implications_per_unknown": max(all_unk_impls) if all_unk_impls else "",
        "max_existential_var_degree": max(all_ex_degs) if all_ex_degs else "",
        "max_raw_prem_type_depth": max(all_raw_prem_d) if all_raw_prem_d else "",
        "max_unified_prem_term_depth": max(all_uni_term_d) if all_uni_term_d else "",
        "max_unified_prem_index_depth": max(all_uni_idx_d) if all_uni_idx_d else "",
        "max_raw_prefix_blocks": max(all_raw_blk) if all_raw_blk else "",
        "max_raw_prefix_alternations": max(all_raw_alt) if all_raw_alt else "",
        "max_eff_prefix_blocks": max(all_eff_blk) if all_eff_blk else "",
        "max_eff_prefix_alternations": max(all_eff_alt) if all_eff_alt else "",
        "e2_def_exports": e2_def,
        "e2_cond_shape_exports": e2_cond,
        "e2_comp_exports": e2_comp,
        "e2_eligible_strict": e2_strict,
        "e2_eligible_anchor_strip": e2_anchor,
        "fixture_sha256": run_rec["fixture_sha256"],
    }

    return csv_row, e2_records, {
        "program": name,
        "tier": tier,
        "extraction_status": extraction_status,
        "compiler_outcome": probe_cls["outcome"],
        "parity_status": parity["status"] if parity else "not_run",
        "decl_summary": decl_summary,
        "items_total": len(items),
        "items_committed": items_committed,
        "items_failed": items_failed,
        "items_skipped": items_skipped + items_in_progress,
        "items_direct_proposer": items_direct,
        "items_observed_solver": items_observed_solver,
        "items_normalize_failed": items_norm_failed,
        "item_analyses": item_analyses,
    }


def counter_to_sorted_dict(c: Counter) -> dict:
    return {str(k): c[k] for k in sorted(c)}


def aggregate_corpus(
    csv_rows: list[dict],
    rich_programs: list[dict],
    e2_records: list[dict],
    *,
    historical: dict,
    provenance: dict,
) -> dict:
    """Aggregate corpus-wide totals and exact distributions from per-program records."""
    outcome_counts = Counter(r["compiler_outcome"] for r in csv_rows)
    extraction_counts = Counter(r["extraction_status"] for r in csv_rows)
    parity_counts = Counter(r["parity_status"] for r in csv_rows)

    # Constructors
    ctor_totals = Counter()
    ctor_depths = Counter()
    for p in rich_programs:
        ds = p["decl_summary"]
        for k in (
            "declared_datatypes",
            "named_constructors",
            "extype_constructors",
            "multi_index_constructors",
            "type_only_constructors",
            "mixed_sort_constructors",
            "constructors_with_shared_var_any",
            "constructors_with_shared_type_var",
            "constructors_with_compound_shared_type_var",
            "total_result_index_positions",
            "shared_result_index_positions_any",
            "total_type_index_positions",
            "shared_type_index_positions",
            "shared_vars_any_total",
            "shared_type_vars_total",
            "constructors_with_residual_phi",
            "constructors_with_residual_type_eq",
        ):
            ctor_totals[k] += ds[k]
        for d in ds["constructor_type_index_depths"]:
            ctor_depths[d] += 1

    # Definitions & constraints
    item_totals = Counter()
    branch_totals = Counter()
    unk_impl_dist = Counter()
    unk_cond_impl_dist = Counter()
    unk_type_prem_impl_dist = Counter()
    postcond_impl_dist = Counter()
    ex_var_deg_dist = Counter()
    ex_var_deg_pos_dist = Counter()
    uni_var_deg_dist = Counter()
    pred_u_deg_dist = Counter()
    pred_b_deg_dist = Counter()
    raw_prem_depth_dist = Counter()
    uni_term_depth_dist = Counter()
    uni_idx_depth_dist = Counter()
    raw_prefix_blocks_dist = Counter()
    raw_prefix_alt_dist = Counter()
    raw_prefix_sig_dist = Counter()
    eff_prefix_blocks_dist = Counter()
    eff_prefix_alt_dist = Counter()
    eff_prefix_sig_dist = Counter()
    simplify_merged_defs = 0
    simplify_merged_branches = 0
    retried_items = 0
    diag_retry_items = 0

    for p in rich_programs:
        for k in (
            "items_total",
            "items_committed",
            "items_failed",
            "items_skipped",
            "items_direct_proposer",
            "items_observed_solver",
            "items_normalize_failed",
        ):
            item_totals[k] += p.get(k, 0)
        for ia in p["item_analyses"]:
            if ia["ordinary_attempt_count"] > 1:
                retried_items += 1
            if ia["diagnostic_attempt_count"] > 0:
                diag_retry_items += 1
            ana = ia["analysis"]
            raw_prefix_blocks_dist[ana["raw_prefix"]["blocks"]] += 1
            raw_prefix_alt_dist[ana["raw_prefix"]["alternations"]] += 1
            raw_prefix_sig_dist[ana["raw_prefix"]["signature"]] += 1
            if ana["normalize_error"] is not None:
                continue
            eff_prefix_blocks_dist[ana["effective_prefix"]["blocks"]] += 1
            eff_prefix_alt_dist[ana["effective_prefix"]["alternations"]] += 1
            eff_prefix_sig_dist[ana["effective_prefix"]["signature"]] += 1
            for bk, bv in ana["branch_counts"].items():
                branch_totals[bk] += bv
            branch_totals["prem_alien_branches"] += ana["prem_alien_branches"]
            if ana["merged_by_simplify"] is not None and ana["merged_by_simplify"] > 0:
                simplify_merged_defs += 1
                simplify_merged_branches += ana["merged_by_simplify"]
            for u in ana["unknown_implication_counts"]:
                unk_impl_dist[u["implications"]] += 1
                unk_cond_impl_dist[u["conditional_implications"]] += 1
                unk_type_prem_impl_dist[u["type_premise_implications"]] += 1
            for pc in ana["postcond_implication_counts"]:
                postcond_impl_dist[pc["implications"]] += 1
            for d in ana["existential_var_degrees"]:
                ex_var_deg_dist[d] += 1
            for d in ana["existential_var_degrees_pos"]:
                ex_var_deg_pos_dist[d] += 1
            for d in ana["universal_var_degrees"]:
                uni_var_deg_dist[d] += 1
            for d in ana["pred_u_degrees"]:
                pred_u_deg_dist[d] += 1
            for d in ana["pred_b_degrees"]:
                pred_b_deg_dist[d] += 1
            for d in ana["raw_prem_type_eq_depths"]:
                raw_prem_depth_dist[d] += 1
            for d in ana["unified_prem_term_depths"]:
                uni_term_depth_dist[d] += 1
            for d in ana["unified_prem_index_depths"]:
                uni_idx_depth_dist[d] += 1

    # E2 breakdown
    e2_scope_counts = Counter(r["scope"] for r in e2_records)
    e2_elig_counts = Counter(r["eligibility"] for r in e2_records)
    e2_strict_reasons = Counter()
    e2_anchor_reasons = Counter()
    alien_reason_keys = {
        "alien_atom",
        "alien_subterm",
        "non_type_sort_vars",
        "non_type_equality",
    }
    e2_any_alien_records = 0
    for r in e2_records:
        for reason in r["unsupported_reasons_strict"]:
            e2_strict_reasons[reason] += 1
        for reason in r["unsupported_reasons_after_anchor_strip"]:
            e2_anchor_reasons[reason] += 1
        if set(r["unsupported_reasons_after_anchor_strip"]) & alien_reason_keys:
            e2_any_alien_records += 1

    return {
        "provenance": provenance,
        "historical_counts": historical["counts"],
        "programs": {
            "total": len(csv_rows),
            "compiler_outcomes": dict(sorted(outcome_counts.items())),
            "extraction_statuses": dict(sorted(extraction_counts.items())),
            "parity_statuses": dict(sorted(parity_counts.items())),
        },
        "constructors": {
            **dict(sorted(ctor_totals.items())),
            "type_index_depth_distribution": counter_to_sorted_dict(ctor_depths),
            "max_type_index_depth": max(ctor_depths) if ctor_depths else None,
        },
        "definitions": {
            **dict(sorted(item_totals.items())),
            "items_with_ordinary_retries": retried_items,
            "items_with_diagnostic_retries": diag_retry_items,
            "definitions_merged_by_simplify": simplify_merged_defs,
            "branches_removed_by_simplify": simplify_merged_branches,
        },
        "branches": dict(sorted(branch_totals.items())),
        "implications_per_unknown": {
            "by_definition_or_pred_u": {
                "total_unknowns": sum(unk_impl_dist.values()),
                "distribution": counter_to_sorted_dict(unk_impl_dist),
                "max": max(unk_impl_dist) if unk_impl_dist else None,
                "conditional_distribution": counter_to_sorted_dict(
                    unk_cond_impl_dist
                ),
                "max_conditional": max(unk_cond_impl_dist)
                if unk_cond_impl_dist
                else None,
                "type_premise_distribution": counter_to_sorted_dict(
                    unk_type_prem_impl_dist
                ),
            },
            "by_postcond_pred_b": {
                "total_unknowns": sum(postcond_impl_dist.values()),
                "distribution": counter_to_sorted_dict(postcond_impl_dist),
                "max": max(postcond_impl_dist) if postcond_impl_dist else None,
            },
            "by_existential_first_order_var": {
                "total_binders": sum(ex_var_deg_dist.values()),
                "distribution_non_empty_branches": counter_to_sorted_dict(
                    ex_var_deg_dist
                ),
                "distribution_counted_positive_branches": counter_to_sorted_dict(
                    ex_var_deg_pos_dist
                ),
                "max_non_empty": max(ex_var_deg_dist) if ex_var_deg_dist else None,
                "max_counted_positive": max(ex_var_deg_pos_dist)
                if ex_var_deg_pos_dist
                else None,
            },
            "by_universal_first_order_var": {
                "total_binders": sum(uni_var_deg_dist.values()),
                "distribution_non_empty_branches": counter_to_sorted_dict(
                    uni_var_deg_dist
                ),
                "max_non_empty": max(uni_var_deg_dist) if uni_var_deg_dist else None,
            },
            "by_pred_u_incidence": {
                "total_predicates": sum(pred_u_deg_dist.values()),
                "distribution_non_empty_branches": counter_to_sorted_dict(
                    pred_u_deg_dist
                ),
            },
            "by_pred_b_incidence": {
                "total_predicates": sum(pred_b_deg_dist.values()),
                "distribution_non_empty_branches": counter_to_sorted_dict(
                    pred_b_deg_dist
                ),
            },
        },
        "premise_depth": {
            "raw_type_eq_endpoint_depth": {
                "branches_with_type_eq_premise": sum(raw_prem_depth_dist.values()),
                "distribution": counter_to_sorted_dict(raw_prem_depth_dist),
                "max": max(raw_prem_depth_dist) if raw_prem_depth_dist else None,
            },
            "unified_mgu_term_depth": {
                "unifiable_branches": sum(uni_term_depth_dist.values()),
                "distribution": counter_to_sorted_dict(uni_term_depth_dist),
                "max": max(uni_term_depth_dist) if uni_term_depth_dist else None,
            },
            "unified_mgu_datatype_index_depth": {
                "branches_with_datatype_head": sum(uni_idx_depth_dist.values()),
                "distribution": counter_to_sorted_dict(uni_idx_depth_dist),
                "max": max(uni_idx_depth_dist) if uni_idx_depth_dist else None,
            },
        },
        "prefix_alternation": {
            "raw_compiler_prefix": {
                "definitions_observed": sum(raw_prefix_blocks_dist.values()),
                "blocks_distribution": counter_to_sorted_dict(raw_prefix_blocks_dist),
                "alternations_distribution": counter_to_sorted_dict(
                    raw_prefix_alt_dist
                ),
                "signature_distribution": dict(sorted(raw_prefix_sig_dist.items())),
                "max_blocks": max(raw_prefix_blocks_dist)
                if raw_prefix_blocks_dist
                else None,
                "max_alternations": max(raw_prefix_alt_dist)
                if raw_prefix_alt_dist
                else None,
            },
            "effective_jcaqp_prefix": {
                "definitions_normalized": sum(eff_prefix_blocks_dist.values()),
                "blocks_distribution": counter_to_sorted_dict(eff_prefix_blocks_dist),
                "alternations_distribution": counter_to_sorted_dict(
                    eff_prefix_alt_dist
                ),
                "signature_distribution": dict(sorted(eff_prefix_sig_dist.items())),
                "max_blocks": max(eff_prefix_blocks_dist)
                if eff_prefix_blocks_dist
                else None,
                "max_alternations": max(eff_prefix_alt_dist)
                if eff_prefix_alt_dist
                else None,
            },
        },
        "e2_export": {
            "total_records": len(e2_records),
            "by_scope": dict(sorted(e2_scope_counts.items())),
            "by_eligibility": dict(sorted(e2_elig_counts.items())),
            "records_with_any_alien_or_non_type_reason": e2_any_alien_records,
            "unsupported_reasons_strict": dict(sorted(e2_strict_reasons.items())),
            "unsupported_reasons_after_anchor_strip": dict(
                sorted(e2_anchor_reasons.items())
            ),
        },
    }


CSV_FIELDS = [
    "program",
    "tier",
    "flags",
    "compiler_outcome",
    "parity_status",
    "extraction_status",
    "named_constructors",
    "multi_index_constructors",
    "constructors_shared_any",
    "constructors_shared_type",
    "constructors_compound_shared_type",
    "max_constructor_type_index_depth",
    "items_total",
    "items_committed",
    "items_failed",
    "items_skipped",
    "items_direct_proposer",
    "items_observed_solver",
    "items_normalize_failed",
    "max_implications_per_unknown",
    "max_existential_var_degree",
    "max_raw_prem_type_depth",
    "max_unified_prem_term_depth",
    "max_unified_prem_index_depth",
    "max_raw_prefix_blocks",
    "max_raw_prefix_alternations",
    "max_eff_prefix_blocks",
    "max_eff_prefix_alternations",
    "e2_def_exports",
    "e2_cond_shape_exports",
    "e2_comp_exports",
    "e2_eligible_strict",
    "e2_eligible_anchor_strip",
    "fixture_sha256",
]


def verify_corpus_pin(
    manifest_path: Path, corpus_rev: str, rows: list[dict]
) -> str:
    """Verify bench/programs.tsv and every selected fixture match their Git blobs at corpus_rev."""
    blob = git_output(
        ["rev-parse", f"{corpus_rev}:bench/programs.tsv"]
    ).strip()
    current_blob = git_output(["hash-object", str(manifest_path)]).strip()
    if blob != current_blob:
        raise RuntimeError(
            f"manifest blob mismatch: worktree {current_blob} != {corpus_rev} {blob}"
        )
    tree_out = git_output(["ls-tree", f"{corpus_rev}:examples/"])
    pinned_blobs: dict[str, str] = {}
    for line in tree_out.splitlines():
        if not line.strip():
            continue
        meta, fname = line.split("\t", 1)
        if fname.endswith(".gadt"):
            pinned_blobs[fname[:-5]] = meta.split()[2]
    mismatches: list[str] = []
    for r in rows:
        name = r["program"]
        expected = pinned_blobs.get(name)
        actual = git_output(["hash-object", str(r["gadt_path"])]).strip()
        if expected is None:
            mismatches.append(f"{name}: absent at {corpus_rev}")
        elif actual != expected:
            mismatches.append(f"{name}: {actual} != {expected}")
    if mismatches:
        raise RuntimeError(
            f"fixture blob mismatch against {corpus_rev}: "
            + "; ".join(mismatches[:10])
        )
    return blob


def binary_input(path: Path) -> dict:
    checkout = git_repo_root(path.parent)
    return {
        "path": str(path),
        "sha256": evaluate.file_sha256(str(path)),
        "checkout_rev": (
            git_output(["rev-parse", "HEAD"], cwd=checkout).strip()
            if (checkout / ".git").exists() else None
        ),
    }


def regeneration_command(args: argparse.Namespace) -> str:
    """Replay from the extractor root. The script builds each executable not named here."""
    cmd = ["python3", "bench/constraint_shapes.py"]
    if args.parity:
        cmd.append("--parity")
    for flag, value in (
        ("--probe-bin", args.probe_bin),
        ("--main-bin", args.main_bin if args.parity else None),
        ("--examples-dir", args.examples_dir),
        ("--manifest", args.manifest if args.manifest != str(PINNED_MANIFEST) else None),
        ("--out-dir", args.out_dir if args.out_dir != str(DEFAULT_OUT_DIR) else None),
    ):
        if value is not None:
            cmd.extend([flag, str(Path(value).resolve())])
    cmd.extend(["--corpus-rev", args.corpus_rev, "--historical-rev", args.historical_rev,
                "--timeout", str(args.timeout), "--check-timeout", str(args.check_timeout),
                "--jobs", str(args.jobs)])
    if not args.verify_pin:
        cmd.append("--no-verify-pin")
    if args.only:
        cmd.extend(["--only", *args.only])
    return shlex.join(cmd)


def build_default_binaries(args: argparse.Namespace) -> None:
    """Build the executables the run reads from _build. Never rebuild a supplied one."""
    targets = []
    if args.probe_bin is None:
        targets.append("src/ShapeProbe.exe")
    if args.parity and args.main_bin is None:
        targets.append("src/Main.exe")
    if targets:
        evaluate.dune_build(*targets, check=True)


def run_corpus(args: argparse.Namespace) -> dict:
    # Before the paths are resolved, since a build can replace a link.
    build_default_binaries(args)
    manifest_path = Path(args.manifest).resolve()
    examples_dir = resolve_examples_dir(args)
    probe_bin = Path(args.probe_bin).resolve() if args.probe_bin is not None else DEFAULT_PROBE_BIN.resolve()
    main_bin = None
    if args.parity:
        main_bin = Path(args.main_bin).resolve() if args.main_bin is not None else DEFAULT_MAIN_BIN.resolve()
    out_dir = Path(args.out_dir).resolve()

    if not probe_bin.is_file():
        raise FileNotFoundError(f"ShapeProbe binary not found: {probe_bin}")
    if args.parity and (main_bin is None or not main_bin.is_file()):
        raise FileNotFoundError(f"Main binary not found for parity: {main_bin}")

    extractor_rev = git_output(["rev-parse", "HEAD"]).strip()
    probe_input = binary_input(probe_bin)
    main_input = binary_input(main_bin) if main_bin is not None else None
    rows = load_validated_manifest(manifest_path, examples_dir)
    if args.only:
        wanted = set(args.only)
        unknown = wanted - {r["program"] for r in rows}
        if unknown:
            raise ValueError(f"unknown --only program(s): {sorted(unknown)}")
        rows = [r for r in rows if r["program"] in wanted]

    manifest_blob = (
        verify_corpus_pin(manifest_path, args.corpus_rev, rows)
        if args.verify_pin
        else git_output(["hash-object", str(manifest_path)]).strip()
    )
    manifest_sha256 = evaluate.file_sha256(str(manifest_path))
    historical = compute_historical_comparison(
        load_validated_manifest(manifest_path, examples_dir),
        historical_rev=args.historical_rev,
        corpus_rev=args.corpus_rev,
    )

    csv_rows: list[dict] = []
    rich_programs: list[dict] = []
    e2_records: list[dict] = []
    parity_mismatches: list[dict] = []

    def _exec_row(row: dict) -> dict:
        return run_one_program(
            row,
            probe_bin=probe_bin,
            main_bin=main_bin,
            timeout_s=args.timeout,
            check_timeout_ms=args.check_timeout,
            check_parity=args.parity,
        )

    if args.jobs > 1 and len(rows) > 1:
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            run_recs = list(pool.map(_exec_row, rows))
    else:
        run_recs = [_exec_row(row) for row in rows]

    for row, run_rec in zip(rows, run_recs):
        if run_rec["parity"] and run_rec["parity"]["status"] not in (
            "exact_match",
            "both_timeout",
        ):
            parity_mismatches.append(
                {"program": row["program"], "parity": run_rec["parity"]}
            )
        csv_row, prog_e2, rich = summarize_program_result(
            run_rec, corpus_rev=args.corpus_rev
        )
        csv_rows.append(csv_row)
        e2_records.extend(prog_e2)
        rich_programs.append(rich)

    provenance = {
        "corpus_rev": args.corpus_rev,
        "extractor_rev": extractor_rev,
        "extractor_sha256": evaluate.file_sha256(__file__),
        "probe_bin": probe_input,
        "main_bin": main_input,
        "examples_dir": str(examples_dir or ROOT / "examples"),
        "fixture_overrides": {
            row["program"]: str(row["gadt_path"]) for row in rows
            if row["gadt_path"].parent != (examples_dir or ROOT / "examples")
        },
        "verify_pin": args.verify_pin,
        "manifest_path": os.path.relpath(manifest_path, ROOT),
        "manifest_git_blob": manifest_blob,
        "manifest_sha256": manifest_sha256,
        "historical_rev": args.historical_rev,
        "common_flags": [
            "-no_verif",
            "-no_ml",
            "-check_timeout",
            str(args.check_timeout),
        ],
        "per_program_timeout_seconds": args.timeout,
        "parity_checked": bool(args.parity),
        "parity_mismatches": parity_mismatches,
        "toolchain": {
            "ocaml": evaluate.first_line(["ocaml", "-version"]),
            "z3": evaluate.first_line(["z3", "-version"]),
            "python": evaluate.first_line([sys.executable, "--version"]),
        },
        "regeneration_command": regeneration_command(args),
    }

    summary = aggregate_corpus(
        csv_rows,
        rich_programs,
        e2_records,
        historical=historical,
        provenance=provenance,
    )

    out_dir.mkdir(parents=True, exist_ok=True)
    with open(out_dir / "programs.csv", "w", encoding="utf-8", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=CSV_FIELDS)
        writer.writeheader()
        writer.writerows(csv_rows)

    (out_dir / "summary.json").write_text(
        json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    (out_dir / "historical_comparison.json").write_text(
        json.dumps(historical, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    (out_dir / "provenance.json").write_text(
        json.dumps(provenance, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    with open(out_dir / "e2_one_implication.jsonl", "w", encoding="utf-8") as f:
        for rec in e2_records:
            f.write(json.dumps(rec, sort_keys=True) + "\n")

    if parity_mismatches:
        raise RuntimeError(
            f"compiler parity mismatch on {len(parity_mismatches)} program(s): "
            + ", ".join(m["program"] for m in parity_mismatches[:10])
        )
    return summary


def add_examples_dir_argument(parser: argparse.ArgumentParser) -> None:
    parser.add_argument("--examples-dir", help="Read all fixtures from this directory.")


def resolve_examples_dir(args: argparse.Namespace) -> Path | None:
    # Only an explicit directory overrides the pinned equality fixtures.
    return Path(args.examples_dir).resolve() if args.examples_dir is not None else None


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        description="Extract FSCD E1 constraint shapes and E2 one-implication instances."
    )
    p.add_argument("--manifest", default=str(PINNED_MANIFEST))
    add_examples_dir_argument(p)
    p.add_argument("--probe-bin", help="Use a prebuilt ShapeProbe.exe.")
    p.add_argument("--main-bin", help="Use a prebuilt Main.exe for parity.")
    p.add_argument("--out-dir", default=str(DEFAULT_OUT_DIR))
    p.add_argument("--corpus-rev", default=PINNED_CORPUS_REV)
    p.add_argument("--historical-rev", default=HISTORICAL_REV)
    p.add_argument("--timeout", type=evaluate.whole_time_limit, default=180)
    p.add_argument("--check-timeout", type=int, default=60000)
    p.add_argument("--jobs", type=int, default=1)
    p.add_argument(
        "--parity",
        action="store_true",
        help="Run Main.exe alongside ShapeProbe.exe and assert exact parity.",
    )
    p.add_argument(
        "--verify-pin",
        action="store_true",
        default=True,
        help="Verify the manifest matches bench/programs.tsv at --corpus-rev (default: true).",
    )
    p.add_argument(
        "--no-verify-pin",
        dest="verify_pin",
        action="store_false",
    )
    p.add_argument(
        "--only",
        nargs="+",
        default=None,
        help="Run only the named manifest program(s) (for debugging).",
    )
    return p


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    if args.check_timeout < 0:
        parser.error("--check-timeout must be non-negative")
    summary = run_corpus(args)
    print(
        f"E1 complete: {summary['programs']['total']} programs, "
        f"{summary['constructors']['named_constructors']} named constructors, "
        f"{summary['definitions']['items_observed_solver']} observed solver items, "
        f"{summary['e2_export']['total_records']} E2 one-implication records"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

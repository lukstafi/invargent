#!/usr/bin/env python3
"""FSCD E2 (#689): certificate search, original-equation validation, and Lean replay
over the one-implication records exported by FSCD E1 (#688).

Boundary (fail-closed allowlist)
--------------------------------
Inputs read:
  - bench/results/constraint_shapes/e2_one_implication.jsonl
    Schema 2 carries omitted_stubs. Check each summary for consistency.
    Qualified rows must also justify the anchor strip, even with --allow-unpinned.
    Accept the published schema 1 pin and its schema 2 regeneration by default.
    Only the published SHA-256 admits schema 1 without summaries.
  - bench/results/constraint_shapes/provenance.json
  - bench/results/constraint_shapes/programs.csv
  - bench/results/constraint_shapes/summary.json
  - bench/programs_0014e1ea.tsv by default (SHA-256 verified against provenance.json)
  - Manifest fixtures selected by constraint_shapes.load_validated_manifest.
    An explicit --examples-dir supplies all fixtures, including the two
    equality examples that otherwise come from the pinned corpus.
  - Optional: ShapeProbe.exe (--verify-stubs) for that schema 1 pin only
  - Optional: `lake env lean --stdin` in lean/ (--lean-replay) for Problem.solve and
    JCA.DAG.check / JCA.DAG.Family.verify replay.

Qualification allowlist (mutually exclusive E2 tiers; E1's eligibility field is
preserved verbatim):
  1. direct_strict: scope == "definition", E1 eligibility == "eligible_direct_strict",
     zero non-equation atoms, zero auxiliary branches, zero omitted stubs, pure
     Type_sort, raw_prefix == eff_prefix, nontrivial finite signature with a nullary
     constant.
  2. anchor_stripped: scope == "definition", E1 eligibility == "eligible_after_anchor_strip",
     zero auxiliary branches, item_has_written == item_has_rigid_written ==
     solver_has_written_arg == False, single outermost bare-variable pred_u premise
     anchor (verified against full_prefix_blocks via orig_id and, for schema 2 or --verify-stubs,
     matching omitted existential instantiation stub), pure Type_sort, nontrivial
     finite signature with a nullary constant.
  3. two_row_data_shape: scope == "one_conditional_with_shape", E1 eligibility ==
     "requires_translation", unsupported_reasons_after_anchor_strip ==
     ["unconditional_shape_branch"], zero negative or empty-conclusion branches,
     item_has_written == item_has_rigid_written == solver_has_written_arg == False,
     identical single outermost bare-variable pred_u premise anchor (or none) on main
     and unconditional shape branches, empty premise on every unconditional shape
     branch, and every variable occurring in any unconditional shape branch lies in
     the leading existential block (Active.Datum U, before all universal variables).
     Checked as a two-row common-witness JCA.DAG.Family via Family.verify (not as a
     single-implication prop:certificate instance).

Deliberately excluded / refused (never projected or silently relaxed):
  - Multi-sort / alien atoms, variables, subterms, or non-type equalities.
  - Recursive or second-order predicate conclusions (PredVarU in conclusion),
    postconditions (PredVarB), RetType, NotEx, Extype/package obligations,
    negative CFalse branches, empty-conclusion branches.
  - Component-scope records (standalone_typability_not_implied).
  - Any written-signature anchor strip or non-data unconditional shape branch.
  - Malformed graphs, arity mismatches, missing nullary constants, duplicate IDs,
    prefix bijection failures, or manifest/export hash mismatches.

Outputs use a trusted directory. Ordinary file writes create absent files,
truncate regular files and follow symlinks. FIFOs, devices, descriptor paths
and other special files get OS semantics and may block or fail.

Verdicts (strict four-way partition):
  - "witness": validated by independent Python original-equation check AND (under
    --lean-replay) Lean Problem.solve == .answer and JCA.DAG.check / Family.verify.
  - "negative": ONLY from Lean's JCA.Decision.Syntax.Problem.solve returning .no on a
    well-formed translated problem (never produced by Python alone).
  - "limit": subprocess wall-clock timeout or configured resource stop (undecided).
  - "excluded": outside the allowlist above.
"""

from __future__ import annotations

import argparse
from collections import Counter
import csv
import json
import math
import os
from pathlib import Path
import re
import shlex
import signal
import subprocess
import sys
import time
from typing import Any
from urllib.parse import quote

BENCH_DIR = Path(__file__).resolve().parent
ROOT = BENCH_DIR.parent
if str(BENCH_DIR) not in sys.path:
    sys.path.insert(0, str(BENCH_DIR))

import constraint_shapes as cs  # noqa: E402
import evaluate  # noqa: E402

DEFAULT_E1_DIR = BENCH_DIR / "results" / "constraint_shapes"
DEFAULT_OUT_DIR = BENCH_DIR / "results" / "certificate_search"
DEFAULT_LEAN_DIR = cs.git_repo_root(ROOT) / "lean"
PINNED_E1_JSONL_SHA256 = (
    "5d1b64087c70fa21d08a552aefdc1222eef6d5033d204e8de12edd348f79be08"
)
PINNED_E1_EXPORTS = (
    PINNED_E1_JSONL_SHA256,
    "4fb01e0c8a4f3f7119421dbf7177151251459bc0d952b53be3bb18fee17d88ce",
)
E2_SEARCH_SCHEMA_VERSION = 1

KNOWN_SCOPES = frozenset({"definition", "component", "one_conditional_with_shape"})
KNOWN_E1_ELIGIBILITIES = frozenset(
    {
        "eligible_direct_strict",
        "eligible_after_anchor_strip",
        "eligible_component_strict",
        "eligible_component_after_anchor_strip",
        "requires_translation",
    }
)
KNOWN_NODE_KINDS = frozenset({"var", "app", "alien"})
KNOWN_NON_EQ_KINDS = frozenset(
    {"cfalse", "pred_u", "pred_b", "notex", "rettype", "alien_atom"}
)


# ---------------------------------------------------------------------------
# Generic helpers
# ---------------------------------------------------------------------------


def canonical_json(obj: Any) -> str:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def certificate_bound(n: int, m: int, r: int) -> tuple[int, int, int]:
    """Exact FSCD #683 / lean/JCA/Certificate/Small.lean certificateBound n m r."""
    L = (2 * n + m) * (n + 1)
    M = 2 * n * L + m
    K = M + n + (M * r + n) * (M + n + 1)
    return L, M, K


def expr_vars(e: tuple) -> set[int]:
    if e[0] == "var":
        return {e[1]}
    out: set[int] = set()
    for a in e[2]:
        out.update(expr_vars(a))
    return out


def expr_subst(e: tuple, mapping: dict[int, tuple]) -> tuple:
    if e[0] == "var":
        return mapping.get(e[1], e)
    return ("app", e[1], tuple(expr_subst(a, mapping) for a in e[2]))


def ground_expr(e: tuple, base_const: tuple) -> tuple:
    """Replace every variable leaf in an Expr with base_const."""
    if e[0] == "var":
        return base_const
    return ("app", e[1], tuple(ground_expr(a, base_const) for a in e[2]))


class ExprDagInterner:
    """Bottom-up deduplicating interner from ranked Expr trees to shared DAG nodes."""

    def __init__(self) -> None:
        self.nodes: list[dict] = []
        self._intern: dict[tuple, int] = {}

    def intern(self, e: tuple) -> int:
        if e[0] == "var":
            key = ("var", e[1])
            if key not in self._intern:
                nid = len(self.nodes)
                self._intern[key] = nid
                self.nodes.append({"id": nid, "k": "var", "var": e[1]})
            return self._intern[key]
        child_ids = tuple(self.intern(a) for a in e[2])
        key = ("app", e[1], child_ids)
        if key not in self._intern:
            nid = len(self.nodes)
            self._intern[key] = nid
            self.nodes.append(
                {"id": nid, "k": "app", "symbol": e[1], "args": list(child_ids)}
            )
        return self._intern[key]


def expr_to_unify_term(e: tuple) -> dict:
    """Convert ranked Expr to constraint_shapes.unify_type_eqs term representation."""
    if e[0] == "var":
        return {"k": "var", "v": e[1]}
    return {
        "k": "cons",
        "name": f"sym_{e[1]}",
        "args": [expr_to_unify_term(a) for a in e[2]],
    }


def unify_term_to_expr(t: dict) -> tuple:
    if t["k"] == "var":
        return ("var", t["v"])
    if t["k"] == "cons" and t["name"].startswith("sym_"):
        sid = int(t["name"][4:])
        return ("app", sid, tuple(unify_term_to_expr(a) for a in t["args"]))
    raise ValueError(f"unexpected unified term shape: {t!r}")


def unify_expr_eqs(eqs: list[tuple[tuple, tuple]]) -> dict[int, tuple] | None:
    """Reuse constraint_shapes.unify_type_eqs over ranked symbol-ID Expr equations."""
    raw = [(expr_to_unify_term(l), expr_to_unify_term(r)) for l, r in eqs]
    mgu = cs.unify_type_eqs(raw)
    if mgu is None:
        return None
    return {v: unify_term_to_expr(t) for v, t in mgu.items()}


def render_expr(
    e: tuple,
    sym_names: dict[int, str],
    var_names: dict[int, str],
) -> str:
    if e[0] == "var":
        return var_names.get(e[1], f"v{e[1]}")
    name = sym_names.get(e[1], f"s{e[1]}")
    args = [render_expr(a, sym_names, var_names) for a in e[2]]
    if not args:
        return name
    if name == "->" and len(args) == 2:
        return f"({args[0]} -> {args[1]})"
    return f"{name}({', '.join(args)})"


def intern_strategy_dag(bodies: list[tuple]) -> tuple[list[dict], list[int]]:
    """Intern all n strategy bodies bottom-up into one shared DAG with n roots."""
    interner = ExprDagInterner()
    roots = [interner.intern(b) for b in bodies]
    return interner.nodes, roots


def unfold_dag(nodes: list[dict], n_vars: int, arities: list[int]) -> list[tuple]:
    """Validate and unfold a bottom-up shared DAG to Expr trees."""
    unfolded: list[tuple] = []
    n_syms = len(arities)
    for idx, node in enumerate(nodes):
        if node.get("id") != idx:
            raise ValueError(f"DAG node id mismatch at {idx}: {node.get('id')!r}")
        k = node.get("k")
        if k == "var":
            v = node.get("var")
            if not isinstance(v, int) or not (0 <= v < n_vars):
                raise ValueError(f"DAG node {idx}: invalid var {v!r} (n_vars={n_vars})")
            unfolded.append(("var", v))
        elif k == "app":
            sid = node.get("symbol")
            args = node.get("args")
            if not isinstance(sid, int) or not (0 <= sid < n_syms):
                raise ValueError(f"DAG node {idx}: invalid symbol {sid!r}")
            if not isinstance(args, list) or len(args) != arities[sid]:
                raise ValueError(
                    f"DAG node {idx}: arity mismatch for symbol {sid}: "
                    f"got {len(args) if isinstance(args, list) else args!r}, expected {arities[sid]}"
                )
            child_exprs = []
            for c in args:
                if not isinstance(c, int) or not (0 <= c < idx):
                    raise ValueError(
                        f"DAG node {idx}: non-topological or out-of-range child {c!r}"
                    )
                child_exprs.append(unfolded[c])
            unfolded.append(("app", sid, tuple(child_exprs)))
        else:
            raise ValueError(f"DAG node {idx}: unsupported node kind {k!r}")
    return unfolded


# ---------------------------------------------------------------------------
# E1 loading and cross-reconciliation
# ---------------------------------------------------------------------------


def load_and_reconcile_e1(
    *,
    e1_dir: Path = DEFAULT_E1_DIR,
    manifest_path: Path = cs.PINNED_MANIFEST,
    examples_dir: Path | None = None,
    verify_pin: bool = False,
    expected_jsonl_sha256: str | tuple[str, ...] | None = PINNED_E1_EXPORTS,
) -> dict[str, Any]:
    """Load E1 export artifacts and verify full cross-file reconciliation."""
    prov_path = e1_dir / "provenance.json"
    summary_path = e1_dir / "summary.json"
    programs_csv_path = e1_dir / "programs.csv"
    jsonl_path = e1_dir / "e2_one_implication.jsonl"

    for p in (prov_path, summary_path, programs_csv_path, jsonl_path, manifest_path):
        if not p.is_file():
            raise FileNotFoundError(f"missing required E1/manifest file: {p}")

    manifest_rows = cs.load_validated_manifest(manifest_path, examples_dir)
    manifest_by_prog = {r["program"]: r for r in manifest_rows}
    manifest_sha256 = evaluate.file_sha256(str(manifest_path))

    provenance = json.loads(prov_path.read_text(encoding="utf-8"))
    summary = json.loads(summary_path.read_text(encoding="utf-8"))

    if provenance.get("manifest_sha256") != manifest_sha256:
        raise ValueError(
            f"manifest SHA-256 mismatch: {manifest_path} has {manifest_sha256}, "
            f"provenance.json pins {provenance.get('manifest_sha256')}"
        )

    corpus_rev = provenance["corpus_rev"]
    if verify_pin:
        blob = cs.verify_corpus_pin(manifest_path, corpus_rev, manifest_rows)
        if blob != provenance.get("manifest_git_blob"):
            raise ValueError(
                f"manifest Git blob mismatch: {blob} != {provenance.get('manifest_git_blob')}"
            )

    jsonl_sha256 = evaluate.file_sha256(str(jsonl_path))
    if isinstance(expected_jsonl_sha256, str):
        expected_jsonl_sha256 = (expected_jsonl_sha256,)
    if expected_jsonl_sha256 is not None and jsonl_sha256 not in expected_jsonl_sha256:
        raise ValueError(
            f"E1 JSONL SHA-256 mismatch: {jsonl_sha256} != pinned {expected_jsonl_sha256}"
        )

    # Load and validate every E1 JSONL record in order.
    records: list[dict] = []
    seen_ids: set[str] = set()
    for line_no, raw_line in enumerate(
        jsonl_path.read_text(encoding="utf-8").splitlines(), start=1
    ):
        if not raw_line.strip():
            continue
        rec = json.loads(raw_line)
        version = rec.get("e2_schema_version")
        if type(version) is not int or version not in (1, 2):
            raise ValueError(
                f"{jsonl_path}:{line_no}: unsupported e2_schema_version "
                f"{rec.get('e2_schema_version')!r}"
            )
        rec_id = rec.get("id")
        if not isinstance(rec_id, str) or not rec_id:
            raise ValueError(f"{jsonl_path}:{line_no}: missing id")
        if rec_id in seen_ids:
            raise ValueError(f"{jsonl_path}:{line_no}: duplicate E1 id {rec_id!r}")
        seen_ids.add(rec_id)
        if rec.get("scope") not in KNOWN_SCOPES:
            raise ValueError(
                f"{jsonl_path}:{line_no} ({rec_id}): unknown scope {rec.get('scope')!r}"
            )
        if rec.get("eligibility") not in KNOWN_E1_ELIGIBILITIES:
            raise ValueError(
                f"{jsonl_path}:{line_no} ({rec_id}): unknown eligibility "
                f"{rec.get('eligibility')!r}"
            )
        prog = rec.get("program")
        if prog not in manifest_by_prog:
            raise ValueError(
                f"{jsonl_path}:{line_no} ({rec_id}): program {prog!r} absent from manifest"
            )
        if rec.get("tier") != manifest_by_prog[prog]["tier"]:
            raise ValueError(
                f"{jsonl_path}:{line_no} ({rec_id}): tier {rec.get('tier')!r} != "
                f"manifest {manifest_by_prog[prog]['tier']!r}"
            )
        if rec.get("corpus_rev") != corpus_rev:
            raise ValueError(
                f"{jsonl_path}:{line_no} ({rec_id}): corpus_rev {rec.get('corpus_rev')!r} "
                f"!= {corpus_rev!r}"
            )
        for node in rec.get("term_graph", []):
            if node.get("k") not in KNOWN_NODE_KINDS:
                raise ValueError(f"{rec_id}: unknown term_graph node kind {node.get('k')!r}")
        for bucket in ("prem", "concl"):
            for a in rec.get("non_equation_atoms", {}).get(bucket, []):
                if a.get("k") not in KNOWN_NON_EQ_KINDS:
                    raise ValueError(f"{rec_id}: unknown non_equation_atom kind {a.get('k')!r}")
        errs = cs.validate_e2_record(rec)
        if errs:
            raise ValueError(f"{rec_id}: E1 validate_e2_record failed: {errs}")
        if version == 2:
            validate_stub_summary(rec)
        records.append(rec)

    legacy = jsonl_sha256 == PINNED_E1_JSONL_SHA256
    if not legacy and any(r["e2_schema_version"] == 1 for r in records):
        raise ValueError("schema 1 lacks omitted_stubs and requires the exact E1 pin")

    # Reconcile per-program export counts against programs.csv (all 250 manifest rows).
    csv_rows: list[dict] = []
    with programs_csv_path.open("r", encoding="utf-8", newline="") as f:
        for row in csv.DictReader(f):
            csv_rows.append(row)
    if len(csv_rows) != len(manifest_rows):
        raise ValueError(
            f"programs.csv has {len(csv_rows)} rows != manifest {len(manifest_rows)}"
        )
    if [r["program"] for r in csv_rows] != [r["program"] for r in manifest_rows]:
        raise ValueError(f"programs.csv program order diverges from {manifest_path}")

    by_prog_def: Counter[str] = Counter()
    by_prog_cond: Counter[str] = Counter()
    by_prog_comp: Counter[str] = Counter()
    by_prog_direct: Counter[str] = Counter()
    by_prog_anchor: Counter[str] = Counter()
    for rec in records:
        p = rec["program"]
        sc = rec["scope"]
        if sc == "definition":
            by_prog_def[p] += 1
        elif sc == "one_conditional_with_shape":
            by_prog_cond[p] += 1
        elif sc == "component":
            by_prog_comp[p] += 1
        if rec["eligibility"] == "eligible_direct_strict":
            by_prog_direct[p] += 1
        elif rec["eligibility"] == "eligible_after_anchor_strip":
            by_prog_anchor[p] += 1

    for row in csv_rows:
        p = row["program"]
        checks = [
            ("e2_def_exports", by_prog_def[p]),
            ("e2_cond_shape_exports", by_prog_cond[p]),
            ("e2_comp_exports", by_prog_comp[p]),
            ("e2_eligible_strict", by_prog_direct[p]),
            ("e2_eligible_anchor_strip", by_prog_anchor[p]),
        ]
        for col, expected_cnt in checks:
            if int(row[col]) != expected_cnt:
                raise ValueError(
                    f"programs.csv {col} mismatch for {p}: {row[col]} != {expected_cnt}"
                )

    # Reconcile summary.json e2_export counts.
    e2_sum = summary["e2_export"]
    if e2_sum["total_records"] != len(records):
        raise ValueError(
            f"summary.json total_records {e2_sum['total_records']} != {len(records)}"
        )
    if dict(Counter(r["scope"] for r in records)) != e2_sum["by_scope"]:
        raise ValueError("summary.json by_scope mismatch with JSONL")
    if dict(Counter(r["eligibility"] for r in records)) != e2_sum["by_eligibility"]:
        raise ValueError("summary.json by_eligibility mismatch with JSONL")

    return {
        "manifest_rows": manifest_rows,
        "manifest_by_program": manifest_by_prog,
        "manifest_sha256": manifest_sha256,
        "e1_jsonl_sha256": jsonl_sha256,
        "legacy": legacy,
        "e1_provenance": provenance,
        "e1_summary": summary,
        "records": records,
    }


# ---------------------------------------------------------------------------
# Omitted instantiation-stub verification
# ---------------------------------------------------------------------------


def premise_predicate(rec: dict) -> int | None:
    ids = [a["id"] for a in rec["non_equation_atoms"]["prem"] if a["k"] == "pred_u"]
    return ids[0] if len(ids) == 1 else None


def validate_stub_summary(rec: dict) -> list[dict]:
    """A component can omit the branch that carries a parent stub's predicate."""
    stubs = rec.get("omitted_stubs")
    counts = rec["parent_branch_counts"]
    count = counts.get("stubs")
    if type(count) is not int or not isinstance(stubs, list) or len(stubs) != count:
        raise ValueError(f"{rec['id']}: missing omitted_stubs or stub count mismatch")
    if count + counts["counted_positive"] + counts["cfalse"] != counts["non_empty_concl"]:
        raise ValueError(f"{rec['id']}: stub count mismatch with non-empty branches")
    used = {v["orig_id"] for v in rec["vars"]}
    indices = set(
        rec["parent_branch_indices"] + rec["unconditional_shape_branch_indices"]
        + rec["negative_branch_indices"] + rec["empty_conclusion_branch_indices"]
    )
    for stub in stubs:
        if not isinstance(stub, dict):
            raise ValueError(f"{rec['id']}: malformed omitted stub")
        idx = stub.get("branch_index")
        where = f"{rec['id']}: stub branch {idx}"
        if type(idx) is not int or not 0 <= idx < counts["total"] or idx in indices:
            raise ValueError(f"{where}: invalid or repeated branch index")
        indices.add(idx)
        if type(stub.get("pred_u_id")) is not int:
            raise ValueError(f"{where}: invalid pred_u id")
        kind = stub.get("arg_kind")
        vid = stub.get("var_id")
        fresh = stub.get("fresh_outside_stubs")
        if kind != "var":
            if kind not in ("cons", "fun", "extype", "alien") or any(
                stub.get(k, False) is not None for k in ("var_id", "quant", "fresh_outside_stubs")
            ):
                raise ValueError(f"{where}: malformed non-variable pred_u argument")
            continue
        if type(vid) is not int or type(fresh) is not bool:
            raise ValueError(f"{where}: invalid variable or freshness flag")
        binders = [b["quant"] for b in rec["full_prefix_blocks"] for v in b["vars"] if v == vid]
        if len(binders) != 1 or stub.get("quant") != binders[0]:
            raise ValueError(f"{where}: inconsistent binder for {vid}")
        # A variable absent from a component can still occur in a sibling.
        if (fresh or rec["scope"] != "component") and fresh != (vid not in used):
            raise ValueError(f"{where}: inconsistent freshness for {vid}")
    return stubs


def verify_omitted_stubs(rec: dict, anchor: int | None) -> dict:
    """An anchor strip needs a matching predicate on a fresh existential."""
    stubs = validate_stub_summary(rec)
    if (anchor is None and stubs) or (anchor is not None and not stubs):
        raise ValueError(f"{rec['id']}: anchor and omitted stubs disagree")
    for stub in stubs:
        where = f"{rec['id']}: stub branch {stub['branch_index']}"
        if type(anchor) is not int or stub["pred_u_id"] != anchor:
            raise ValueError(f"{where}: pred_u id does not match anchor {anchor}")
        if stub["arg_kind"] != "var":
            raise ValueError(f"{where}: non-variable pred_u argument")
        if stub["quant"] != "exists":
            raise ValueError(f"{where}: expected an existential binder")
        if not stub["fresh_outside_stubs"]:
            raise ValueError(f"{where}: variable is not fresh")
    return {
        "ok": True,
        "expected_stub_count": rec["parent_branch_counts"]["stubs"],
        "observed_stub_count": len(stubs),
        "expected_pred_u_id": anchor,
        "stubs": stubs,
        "errors": [],
    }


def probe_and_verify_stubs(
    *,
    target_records: list[dict],
    manifest_by_program: dict[str, dict],
    probe_bin: Path,
    corpus_rev: str,
    timeout_s: int = 180,
    check_timeout_ms: int = 60000,
) -> dict[str, dict[str, Any]]:
    """Run ShapeProbe.exe on the unique programs owning target_records and verify
    both omitted stubs and regenerated E2 record parity against the committed JSONL."""
    if not probe_bin.is_file():
        raise FileNotFoundError(f"ShapeProbe binary not found: {probe_bin}")

    progs = sorted({r["program"] for r in target_records})
    regen_e2_by_id: dict[str, dict] = {}
    for prog in progs:
        mrow = manifest_by_program[prog]
        run_rec = cs.run_one_program(
            mrow,
            probe_bin=probe_bin,
            main_bin=None,
            timeout_s=timeout_s,
            check_timeout_ms=check_timeout_ms,
            check_parity=False,
        )
        _, e2_recs, _ = cs.summarize_program_result(run_rec, corpus_rev=corpus_rev)
        for er in e2_recs:
            regen_e2_by_id[er["id"]] = er

    results: dict[str, dict[str, Any]] = {}
    for rec in target_records:
        rec_id = rec["id"]
        regen = regen_e2_by_id.get(rec_id)
        if regen is None:
            raise ValueError(f"{rec_id}: missing from regenerated E1 export")
        stub_verdict = verify_omitted_stubs(regen, premise_predicate(rec))
        # The published pin predates the summaries. Compare every original field.
        original = dict(regen, e2_schema_version=1)
        del original["omitted_stubs"]
        regen_matches = canonical_json(original) == canonical_json(rec)
        stub_verdict["regenerated_record_exact_match"] = regen_matches
        if not regen_matches:
            stub_verdict["ok"] = False
            stub_verdict["errors"].append(
                "regenerated E2 record does not match committed JSONL byte-for-byte"
            )
        results[rec_id] = stub_verdict
    return results


# ---------------------------------------------------------------------------
# Fail-closed qualification, prefix verification, and translation
# ---------------------------------------------------------------------------


def translate_export(e1: dict, verify_stubs: bool, probe_bin: Path) -> tuple[list, dict, str]:
    """Search and disk replay use the same evidence for each qualified anchor."""
    records = e1["records"]
    translated = [classify_and_translate(rec) for rec in records]
    if not e1["legacy"]:
        checks = {tr["id"]: tr["stub_verification"] for tr in translated
                  if "stub_verification" in tr}
        return translated, checks, "omitted_stubs"
    if not verify_stubs:
        return translated, {}, "unchecked"
    anchored = [
        rec for rec, tr in zip(records, translated)
        if tr["qualified"] and tr["anchor_pred_u_id"] is not None
    ]
    checks = probe_and_verify_stubs(
        target_records=anchored,
        manifest_by_program=e1["manifest_by_program"],
        probe_bin=probe_bin,
        corpus_rev=e1["e1_provenance"]["corpus_rev"],
    )
    failed = {k: v for k, v in checks.items() if not v["ok"]}
    if failed:
        raise ValueError(f"omitted stub verification failed: {failed}")
    return translated, checks, "ShapeProbe.exe"


def _outermost_forall_orig_vars(full_prefix_blocks: list[dict]) -> set[int]:
    collapsed = cs.collapse_prefix_blocks(full_prefix_blocks)
    for idx, blk in enumerate(collapsed):
        if blk["quant"] == "forall":
            return set(blk["vars"]) if idx <= 1 else set()
    return set()


def _recompute_projected_prefixes(rec: dict) -> tuple[list[dict], list[dict], list[str]]:
    """Recompute instance_prefix_raw and instance_prefix_effective from full_prefix_blocks
    and vars, returning any discrepancies."""
    errors: list[str] = []
    local_vars = rec["vars"]
    orig_to_local = {v["orig_id"]: v["id"] for v in local_vars}
    used_orig = set(orig_to_local.keys())
    if len(orig_to_local) != len(local_vars):
        errors.append("duplicate orig_id in vars")
    for idx, v in enumerate(local_vars):
        if v["id"] != idx:
            errors.append(f"non-contiguous local var id at index {idx}: {v['id']}")

    full_blocks = rec["full_prefix_blocks"]
    outer_forall_orig = _outermost_forall_orig_vars(full_blocks)
    anchors_orig: set[int] = set()
    for v in local_vars:
        if v.get("is_outer_anchor"):
            if v["orig_id"] not in outer_forall_orig:
                errors.append(
                    f"anchor var local={v['id']} orig={v['orig_id']} is not in outermost forall block"
                )
            anchors_orig.add(v["orig_id"])

    recomp_raw = cs.collapse_prefix_blocks(
        [
            {
                "quant": blk["quant"],
                "vars": [orig_to_local[o] for o in blk["vars"] if o in orig_to_local],
            }
            for blk in full_blocks
        ]
    )
    eff_orig = cs.effective_jcaqp_prefix(full_blocks, used_orig, anchors_orig)
    recomp_eff = cs.collapse_prefix_blocks(
        [
            {
                "quant": blk["quant"],
                "vars": [orig_to_local[o] for o in blk["vars"] if o in orig_to_local],
            }
            for blk in eff_orig
        ]
    )
    if recomp_raw != rec["instance_prefix_raw"]:
        errors.append(
            f"instance_prefix_raw mismatch: recomputed {recomp_raw} != recorded {rec['instance_prefix_raw']}"
        )
    if recomp_eff != rec["instance_prefix_effective"]:
        errors.append(
            f"instance_prefix_effective mismatch: recomputed {recomp_eff} != recorded {rec['instance_prefix_effective']}"
        )
    return recomp_raw, recomp_eff, errors


def _build_binder_bijection(
    eff_prefix: list[dict], n_vars: int
) -> tuple[dict[int, int], list[int], list[bool], list[str]]:
    """Flatten effective prefix into a total bijection local_var <-> solver_var."""
    errors: list[str] = []
    solver_to_local: list[int] = []
    universal: list[bool] = []
    seen: set[int] = set()
    for blk in eff_prefix:
        q = blk.get("quant")
        if q not in ("forall", "exists"):
            errors.append(f"invalid quantifier {q!r} in effective prefix")
            continue
        is_uni = q == "forall"
        for lv in blk.get("vars", []):
            if not isinstance(lv, int) or not (0 <= lv < n_vars):
                errors.append(f"effective prefix var {lv!r} out of range 0..{n_vars - 1}")
                continue
            if lv in seen:
                errors.append(f"duplicate binder {lv} in effective prefix")
                continue
            seen.add(lv)
            solver_to_local.append(lv)
            universal.append(is_uni)
    if len(seen) != n_vars:
        missing = sorted(set(range(n_vars)) - seen)
        errors.append(f"effective prefix omits local vars {missing}")
    local_to_solver = {lv: sv for sv, lv in enumerate(solver_to_local)}
    return local_to_solver, solver_to_local, universal, errors


def _check_signature(sig: list[dict]) -> tuple[list[int], int | None, list[str]]:
    errors: list[str] = []
    arities: list[int] = []
    seen_non_tuple: dict[str, int] = {}
    first_nullary: int | None = None
    for idx, entry in enumerate(sig):
        if entry.get("id") != idx:
            errors.append(f"signature id mismatch at {idx}: {entry.get('id')!r}")
        ar = entry.get("arity")
        if not isinstance(ar, int) or ar < 0:
            errors.append(f"signature {idx}: invalid arity {ar!r}")
            arities.append(0)
            continue
        arities.append(ar)
        if ar == 0 and first_nullary is None:
            first_nullary = idx
        if entry.get("kind") != "tuple":
            name = entry.get("symbol", "")
            if name in seen_non_tuple and seen_non_tuple[name] != ar:
                errors.append(
                    f"inconsistent arity for {name}: {seen_non_tuple[name]} vs {ar}"
                )
            seen_non_tuple[name] = ar
    if first_nullary is None:
        errors.append("no_nullary_constant")
    if len(arities) < 2:
        errors.append("trivial_signature_fewer_than_two_symbols")
    return arities, first_nullary, errors


def _extract_single_anchor_pred_u(
    non_eq: dict,
    term_graph: list[dict],
    anchor_local_ids: set[int],
) -> tuple[int | None, int | None, list[str]]:
    """Validate non_equation_atoms on a branch.
    Returns (pred_u_id, anchor_local_var, errors)."""
    errors: list[str] = []
    if non_eq.get("concl"):
        errors.append("non_empty_conclusion_non_eq_atoms")
    prem_atoms = non_eq.get("prem", [])
    if not prem_atoms:
        return None, None, errors
    if len(prem_atoms) > 1:
        errors.append("multiple_premise_non_eq_atoms")
        return None, None, errors
    a = prem_atoms[0]
    if a.get("k") != "pred_u":
        errors.append(f"unsupported_premise_non_eq_atom:{a.get('k')}")
        return None, None, errors
    arg_nid = a.get("arg")
    if not isinstance(arg_nid, int) or not (0 <= arg_nid < len(term_graph)):
        errors.append("dangling_pred_u_arg_node")
        return None, None, errors
    node = term_graph[arg_nid]
    if node.get("k") != "var":
        errors.append("non_var_pred_u_anchor")
        return None, None, errors
    lv = node["var"]
    if lv not in anchor_local_ids:
        errors.append("pred_u_arg_not_outer_anchor")
        return None, None, errors
    return a["id"], lv, errors


def classify_and_translate(rec: dict) -> dict[str, Any]:
    """Verify the omitted branches before a translated problem reaches the solver."""
    tr = _translate(rec)
    if tr["qualified"] and rec["e2_schema_version"] == 2:
        anchor = tr["anchor_pred_u_id"]
        check = verify_omitted_stubs(rec, anchor)
        if anchor is not None:
            tr["stub_verification"] = check
    return tr


def _translate(rec: dict) -> dict[str, Any]:
    rec_id = rec["id"]
    scope = rec["scope"]
    e1_elig = rec["eligibility"]
    e1_reasons = list(rec.get("unsupported_reasons_after_anchor_strip", []))
    extra_reasons: list[str] = []

    if scope == "component" or rec.get("standalone_typability_not_implied"):
        extra_reasons.append("component_scope_not_standalone")

    # Structural check via E1 validator first.
    e1_struct_errs = cs.validate_e2_record(rec)
    if e1_struct_errs:
        extra_reasons.append("e1_structural_error")

    # Quick reject on explicit non-type/auxiliary obstructions.
    disallowed_e1 = {
        "alien_atom",
        "non_type_sort_vars",
        "alien_subterm",
        "non_type_equality",
        "package_or_extype_obligation",
        "recursive_or_so_pred_concl",
        "negative_cfalse_branch",
        "empty_conclusion_branch",
        "postcond_predvarb",
        "rettype_atom",
        "notex_atom",
        "unbound_variable",
        "inconsistent_symbol_arity",
        "no_nullary_constant",
        "inner_or_non_var_predvaru",
        "multiple_premise_predvaru",
    }
    present_disallowed = [r for r in e1_reasons if r in disallowed_e1]

    # Independent field checks regardless of E1's reason list.
    if any(v.get("sort") != "type" for v in rec["vars"]):
        extra_reasons.append("non_type_sort_vars")
    if any(n.get("k") == "alien" for n in rec["term_graph"]):
        extra_reasons.append("alien_subterm")
    if any(s.get("kind") == "extype" for s in rec["signature"]):
        extra_reasons.append("package_or_extype_obligation")
    if rec.get("negative_branches"):
        extra_reasons.append("negative_cfalse_branch")
    if rec.get("empty_conclusion_branches"):
        extra_reasons.append("empty_conclusion_branch")

    all_eqs = list(rec["premise_equations"]) + list(rec["conclusion_equations"])
    for ub in rec.get("unconditional_shape_branches", []):
        all_eqs.extend(ub.get("premise_equations", []))
        all_eqs.extend(ub.get("conclusion_equations", []))
    if any(e.get("lhs_sort") != "type" or e.get("rhs_sort") != "type" for e in all_eqs):
        extra_reasons.append("non_type_equality")

    arities, first_nullary, sig_errs = _check_signature(rec["signature"])
    if sig_errs:
        extra_reasons.extend(sig_errs)

    _, _, pref_errs = _recompute_projected_prefixes(rec)
    if pref_errs:
        extra_reasons.extend([f"prefix_check:{e}" for e in pref_errs])

    n_vars = len(rec["vars"])
    local_to_solver, solver_to_local, universal, bij_errs = _build_binder_bijection(
        rec["instance_prefix_effective"], n_vars
    )
    if bij_errs:
        extra_reasons.extend([f"binder_bijection:{e}" for e in bij_errs])

    # Check if already excluded before inspecting tier-specific anchor/shape rules.
    if present_disallowed or extra_reasons or scope not in ("definition", "one_conditional_with_shape"):
        reasons = list(dict.fromkeys(e1_reasons + extra_reasons))
        return {
            "id": rec_id,
            "qualified": False,
            "qualification": "excluded",
            "e1_eligibility": e1_elig,
            "exclusion_reasons": reasons,
            "structural_errors": e1_struct_errs + sig_errs + pref_errs + bij_errs,
        }

    anchor_local_ids = {v["id"] for v in rec["vars"] if v.get("is_outer_anchor")}
    has_written = bool(
        rec.get("item_has_written")
        or rec.get("item_has_rigid_written")
        or rec.get("solver_has_written_arg")
    )

    main_pid, main_anchor_lv, main_non_eq_errs = _extract_single_anchor_pred_u(
        rec["non_equation_atoms"], rec["term_graph"], anchor_local_ids
    )
    if main_non_eq_errs:
        reasons = list(dict.fromkeys(e1_reasons + main_non_eq_errs))
        return {
            "id": rec_id,
            "qualified": False,
            "qualification": "excluded",
            "e1_eligibility": e1_elig,
            "exclusion_reasons": reasons,
            "structural_errors": main_non_eq_errs,
        }

    # Remap term_graph into solver coordinates and verify bottom-up unfolding + round-trip.
    remapped_nodes: list[dict] = []
    for node in rec["term_graph"]:
        if node["k"] == "var":
            remapped_nodes.append(
                {"id": node["id"], "k": "var", "var": local_to_solver[node["var"]]}
            )
        elif node["k"] == "app":
            remapped_nodes.append(
                {
                    "id": node["id"],
                    "k": "app",
                    "symbol": node["symbol"],
                    "args": list(node["args"]),
                }
            )
        else:
            raise ValueError(f"unexpected node kind after filter: {node['k']!r}")

    try:
        unfolded = unfold_dag(remapped_nodes, n_vars, arities)
    except ValueError as exc:
        reasons = list(dict.fromkeys(e1_reasons + [f"dag_unfold_error:{exc}"]))
        return {
            "id": rec_id,
            "qualified": False,
            "qualification": "excluded",
            "e1_eligibility": e1_elig,
            "exclusion_reasons": reasons,
            "structural_errors": [str(exc)],
        }

    def eq_pairs(eq_list: list[dict]) -> list[tuple[int, int]]:
        return [(e["lhs"], e["rhs"]) for e in eq_list]

    def eq_exprs(eq_list: list[dict]) -> list[tuple[tuple, tuple]]:
        return [(unfolded[e["lhs"]], unfolded[e["rhs"]]) for e in eq_list]

    # Determine leading datum indices (existential coordinates strictly before first forall).
    first_uni_idx = next((i for i, u in enumerate(universal) if u), n_vars)
    datum_solver_ids = set(range(first_uni_idx))

    if scope == "definition":
        if rec.get("unconditional_shape_branches"):
            return {
                "id": rec_id,
                "qualified": False,
                "qualification": "excluded",
                "e1_eligibility": e1_elig,
                "exclusion_reasons": list(
                    dict.fromkeys(e1_reasons + ["unexpected_unconditional_shape_branch"])
                ),
                "structural_errors": [],
            }
        if main_pid is None:
            # Tier 1: direct_strict
            if (
                e1_elig != "eligible_direct_strict"
                or rec["unsupported_reasons_strict"]
                or rec["instance_prefix_raw"] != rec["instance_prefix_effective"]
                or rec["parent_branch_counts"]["stubs"] != 0
            ):
                return {
                    "id": rec_id,
                    "qualified": False,
                    "qualification": "excluded",
                    "e1_eligibility": e1_elig,
                    "exclusion_reasons": list(
                        dict.fromkeys(e1_reasons + ["direct_strict_precondition_failed"])
                    ),
                    "structural_errors": [],
                }
            qualification = "direct_strict"
        else:
            # Tier 2: anchor_stripped
            if (
                e1_elig != "eligible_after_anchor_strip"
                or has_written
                or len(anchor_local_ids) != 1
                or main_anchor_lv not in anchor_local_ids
            ):
                fail_r = []
                if has_written:
                    fail_r.append("written_signature_present")
                if e1_elig != "eligible_after_anchor_strip":
                    fail_r.append("unexpected_e1_eligibility_for_anchor")
                if len(anchor_local_ids) != 1:
                    fail_r.append("expected_single_outer_anchor")
                return {
                    "id": rec_id,
                    "qualified": False,
                    "qualification": "excluded",
                    "e1_eligibility": e1_elig,
                    "exclusion_reasons": list(dict.fromkeys(e1_reasons + fail_r)),
                    "structural_errors": [],
                }
            qualification = "anchor_stripped"

        return {
            "id": rec_id,
            "qualified": True,
            "qualification": qualification,
            "is_family": False,
            "e1_eligibility": e1_elig,
            "anchor_pred_u_id": main_pid,
            "anchor_local_var": main_anchor_lv,
            "n_vars": n_vars,
            "m_dag_nodes": len(remapped_nodes),
            "q_symbols": len(arities),
            "r_max_arity": max(arities),
            "arities": arities,
            "first_nullary_sid": first_nullary,
            "universal": universal,
            "local_to_solver": local_to_solver,
            "solver_to_local": solver_to_local,
            "dag_nodes": remapped_nodes,
            "unfolded_nodes": unfolded,
            "premise_edges": eq_pairs(rec["premise_equations"]),
            "conclusion_edges": eq_pairs(rec["conclusion_equations"]),
            "premise_exprs": eq_exprs(rec["premise_equations"]),
            "conclusion_exprs": eq_exprs(rec["conclusion_equations"]),
            "rows_edges": [
                (eq_pairs(rec["premise_equations"]), eq_pairs(rec["conclusion_equations"]))
            ],
            "rows_exprs": [
                (eq_exprs(rec["premise_equations"]), eq_exprs(rec["conclusion_equations"]))
            ],
            "signature": rec["signature"],
            "vars": rec["vars"],
        }

    # scope == "one_conditional_with_shape" -> Tier 3: two_row_data_shape
    shape_branches = rec.get("unconditional_shape_branches", [])
    tier3_fails: list[str] = []
    if e1_reasons != ["unconditional_shape_branch"]:
        tier3_fails.append("unexpected_reasons_for_two_row_data_shape")
    if has_written:
        tier3_fails.append("written_signature_present")
    if not shape_branches:
        tier3_fails.append("missing_unconditional_shape_branch")
    if main_pid is not None and len(anchor_local_ids) != 1:
        tier3_fails.append("expected_single_outer_anchor")

    shape_concl_edges: list[tuple[int, int]] = []
    shape_concl_exprs: list[tuple[tuple, tuple]] = []
    for sb in shape_branches:
        if sb.get("premise_equations"):
            tier3_fails.append("non_empty_unconditional_shape_premise")
        sb_pid, sb_anchor_lv, sb_errs = _extract_single_anchor_pred_u(
            sb["non_equation_atoms"], rec["term_graph"], anchor_local_ids
        )
        if sb_errs:
            tier3_fails.extend(sb_errs)
        if sb_pid != main_pid or sb_anchor_lv != main_anchor_lv:
            tier3_fails.append("shape_branch_anchor_mismatch")
        for e in sb.get("conclusion_equations", []):
            lhs_e = unfolded[e["lhs"]]
            rhs_e = unfolded[e["rhs"]]
            used = expr_vars(lhs_e) | expr_vars(rhs_e)
            if not used.issubset(datum_solver_ids):
                tier3_fails.append("non_data_unconditional_shape_branch")
            shape_concl_edges.append((e["lhs"], e["rhs"]))
            shape_concl_exprs.append((lhs_e, rhs_e))

    if tier3_fails:
        return {
            "id": rec_id,
            "qualified": False,
            "qualification": "excluded",
            "e1_eligibility": e1_elig,
            "exclusion_reasons": list(dict.fromkeys(e1_reasons + tier3_fails)),
            "structural_errors": [],
        }

    # Folded problem (D, C0 ++ C1) is used for Problem.solve comparison;
    # two-row family [([], C0), (D, C1)] is checked directly by JCA.DAG.Family.verify.
    cond_prem_edges = eq_pairs(rec["premise_equations"])
    cond_concl_edges = eq_pairs(rec["conclusion_equations"])
    cond_prem_exprs = eq_exprs(rec["premise_equations"])
    cond_concl_exprs = eq_exprs(rec["conclusion_equations"])

    return {
        "id": rec_id,
        "qualified": True,
        "qualification": "two_row_data_shape",
        "is_family": True,
        "e1_eligibility": e1_elig,
        "anchor_pred_u_id": main_pid,
        "anchor_local_var": main_anchor_lv,
        "n_vars": n_vars,
        "m_dag_nodes": len(remapped_nodes),
        "q_symbols": len(arities),
        "r_max_arity": max(arities),
        "arities": arities,
        "first_nullary_sid": first_nullary,
        "universal": universal,
        "local_to_solver": local_to_solver,
        "solver_to_local": solver_to_local,
        "dag_nodes": remapped_nodes,
        "unfolded_nodes": unfolded,
        "premise_edges": cond_prem_edges,
        "conclusion_edges": shape_concl_edges + cond_concl_edges,
        "premise_exprs": cond_prem_exprs,
        "conclusion_exprs": shape_concl_exprs + cond_concl_exprs,
        "rows_edges": [
            ([], shape_concl_edges),
            (cond_prem_edges, cond_concl_edges),
        ],
        "rows_exprs": [
            ([], shape_concl_exprs),
            (cond_prem_exprs, cond_concl_exprs),
        ],
        "signature": rec["signature"],
        "vars": rec["vars"],
    }


# ---------------------------------------------------------------------------
# Python proposal (unify-and-ground ONLY) and independent original-eq validator
# ---------------------------------------------------------------------------


def is_existential_before_universal(universal: list[bool]) -> bool:
    """True when prefix has shape exists* forall* (zero outputs after any forall)."""
    seen_uni = False
    for u in universal:
        if u:
            seen_uni = True
        elif seen_uni:
            return False
    return True


def propose_unify_and_ground(tr: dict[str, Any]) -> list[tuple] | None:
    """Propose a term strategy strictly by unify-and-ground when every existential
    precedes every universal (exists* or exists* forall*). Returns None otherwise
    or if unification fails (never claims a negative verdict)."""
    universal: list[bool] = tr["universal"]
    if not is_existential_before_universal(universal):
        return None
    if not tr["is_family"] and tr["premise_exprs"] and not all(
        not u for u in universal
    ):
        # For one-implication exists* forall* with non-empty premise, unify D ++ C
        # still works when grounded data satisfy D; check via validator afterwards.
        pass
    eqs: list[tuple[tuple, tuple]] = []
    for prem_e, concl_e in tr["rows_exprs"]:
        eqs.extend(prem_e)
        eqs.extend(concl_e)
    mgu = unify_expr_eqs(eqs)
    if mgu is None:
        return None
    base_const = ("app", tr["first_nullary_sid"], ())
    n = tr["n_vars"]

    bodies: list[tuple] = []
    for i in range(n):
        if universal[i]:
            bodies.append(("var", i))
        else:
            t = mgu.get(i, ("var", i))
            bodies.append(ground_expr(t, base_const))
    return bodies


def validate_witness_original(
    tr: dict[str, Any],
    plan_nodes: list[dict],
    plan_roots: list[int],
) -> dict[str, Any]:
    """Independently validate a shared strategy DAG against the original equations."""
    errors: list[str] = []
    n = tr["n_vars"]
    m = tr["m_dag_nodes"]
    r = tr["r_max_arity"]
    arities = tr["arities"]
    universal = tr["universal"]
    base_const = ("app", tr["first_nullary_sid"], ())

    if len(plan_roots) != n:
        return {"ok": False, "errors": [f"expected {n} roots, got {len(plan_roots)}"]}

    try:
        unfolded_plan = unfold_dag(plan_nodes, n, arities)
    except ValueError as exc:
        return {"ok": False, "errors": [f"invalid strategy DAG: {exc}"]}

    k = len(plan_nodes)
    bodies: list[tuple] = []
    for i, root in enumerate(plan_roots):
        if not isinstance(root, int) or not (0 <= root < k):
            errors.append(f"root {i} out of range 0..{k - 1}: {root!r}")
            continue
        bodies.append(unfolded_plan[root])
    if errors:
        return {"ok": False, "errors": errors}

    # 1. Prefix scope check (lem:prefix / Strategy).
    for i in range(n):
        b = bodies[i]
        if universal[i]:
            if b != ("var", i):
                errors.append(f"universal coordinate {i} has non-identity body {b!r}")
        else:
            for v in sorted(expr_vars(b)):
                if not universal[v] or not (v < i):
                    errors.append(
                        f"existential coordinate {i} body illegally references variable {v}"
                    )
    if errors:
        return {"ok": False, "errors": errors}

    body_map = {i: bodies[i] for i in range(n)}

    def sub_eqs(eqs: list[tuple[tuple, tuple]]) -> list[tuple[tuple, tuple]]:
        return [(expr_subst(l, body_map), expr_subst(r, body_map)) for l, r in eqs]

    # 2. Joint consistency across all rows (common witness eta).
    pooled_prem_sub: list[tuple[tuple, tuple]] = []
    for prem_e, _ in tr["rows_exprs"]:
        pooled_prem_sub.extend(sub_eqs(prem_e))
    joint_mgu = unify_expr_eqs(pooled_prem_sub)
    if joint_mgu is None:
        errors.append("consistency failed: pooled premise D[B] is not unifiable")
        return {"ok": False, "errors": errors}

    # Build explicit ground consistency witness eta and verify pooled premise holds at eta.
    eta = {i: ground_expr(joint_mgu.get(i, ("var", i)), base_const) for i in range(n)}
    for lhs, rhs in pooled_prem_sub:
        if expr_subst(lhs, eta) != expr_subst(rhs, eta):
            errors.append("internal check failed: ground witness eta does not satisfy D[B]")
            return {"ok": False, "errors": errors}

    # 3. Separate consistency + entailment on every original row.
    row_checks: list[dict] = []
    for r_idx, (prem_e, concl_e) in enumerate(tr["rows_exprs"]):
        p_sub = sub_eqs(prem_e)
        c_sub = sub_eqs(concl_e)
        row_mgu = unify_expr_eqs(p_sub)
        if row_mgu is None:
            errors.append(f"row {r_idx}: premise D_{r_idx}[B] not unifiable")
            continue
        for eq_idx, (lhs, rhs) in enumerate(c_sub):
            l_nf = expr_subst(lhs, row_mgu)
            r_nf = expr_subst(rhs, row_mgu)
            if l_nf != r_nf:
                errors.append(
                    f"row {r_idx} conclusion eq {eq_idx} not entailed under mgu(D_{r_idx}[B])"
                )
        row_checks.append(
            {
                "row_index": r_idx,
                "premise_eqs": len(prem_e),
                "conclusion_eqs": len(concl_e),
                "passed": not errors,
            }
        )

    if errors:
        return {"ok": False, "errors": errors, "row_checks": row_checks}

    result: dict[str, Any] = {
        "ok": True,
        "errors": [],
        "k_strategy_nodes": k,
        "row_checks": row_checks,
        "ground_witness_eta": eta,
    }

    # 4. One-implication prop:certificate bound check (strictly on non-family instances).
    if not tr["is_family"]:
        L, M, K = certificate_bound(n, m, r)
        result["depth_bound_L"] = L
        result["inspections_bound_M"] = M
        result["certificate_bound_K"] = K
        result["within_certificate_bound"] = k <= K
        if k > K:
            result["ok"] = False
            result["errors"].append(f"strategy DAG size k={k} exceeds K={K}")
    return result


# ---------------------------------------------------------------------------
# Deterministic Lean generation, execution, and Result.answer parsing
# ---------------------------------------------------------------------------


def _lean_expr(e: tuple) -> str:
    if e[0] == "var":
        return f"Expr.var {e[1]}"
    args = ", ".join(_lean_expr(a) for a in e[2])
    return f"Expr.app {e[1]} [{args}]"


def _lean_row(eqs: list[tuple[tuple, tuple]]) -> str:
    pairs = ", ".join(f"({_lean_expr(l)}, {_lean_expr(r)})" for l, r in eqs)
    return f"[{pairs}]"


def _lean_bool(b: bool) -> str:
    return "true" if b else "false"


def _lean_cell(node: dict) -> str:
    if node["k"] == "var":
        return f"Cell.input {node['var']}"
    args = ", ".join(str(c) for c in node["args"])
    return f"Cell.node {node['symbol']} #v[{args}]"


def _lean_edges(edges: list[tuple[int, int]]) -> str:
    return "[" + ", ".join(f"({a}, {b})" for a, b in edges) + "]"


def generate_lean_script(
    tr: dict[str, Any],
    *,
    plan_nodes: list[dict] | None = None,
    plan_roots: list[int] | None = None,
    run_solve: bool = True,
    check_pooled_also: bool = False,
) -> str:
    """Generate deterministic Lean 4 source invoking Problem.solve and/or JCA.DAG.check
    or JCA.DAG.Family.verify directly on E1's original term_graph."""
    arities: list[int] = tr["arities"]
    q = len(arities)
    n = tr["n_vars"]
    m = tr["m_dag_nodes"]
    universal: list[bool] = tr["universal"]

    rank_arms = "\n".join(f"  | {i} => {ar}" for i, ar in enumerate(arities))
    lines = [
        "import JCA.Decision",
        "import JCA.DAG",
        "",
        "open JCA.Decision.Syntax",
        "open JCA.DAG",
        "",
        f"def e2Arities : List Nat := [{', '.join(str(a) for a in arities)}]",
        f"def e2Rank (f : Fin {q}) : Nat :=",
        "  match f.val with",
        rank_arms,
        "  | _ => 0",
        "",
    ]

    if run_solve:
        uni_list = ", ".join(_lean_bool(u) for u in universal)
        lines.extend(
            [
                "def e2SynProb : JCA.Decision.Syntax.Problem :=",
                f"  ⟨e2Arities, [{uni_list}], {_lean_row(tr['premise_exprs'])}, {_lean_row(tr['conclusion_exprs'])}⟩",
                '#eval IO.println s!"SOLVE_RESULT:{(reprStr e2SynProb.solve).replace "\\n" " "}"',
                "",
            ]
        )

    if plan_nodes is not None and plan_roots is not None:
        k = len(plan_nodes)
        mask_vec = ", ".join(_lean_bool(u) for u in universal)
        dag_cells = ", ".join(_lean_cell(nd) for nd in tr["dag_nodes"])
        plan_cells = ", ".join(_lean_cell(nd) for nd in plan_nodes)
        roots_vec = ", ".join(str(rt) for rt in plan_roots)
        lines.extend(
            [
                f"def e2Mask : Mask {n} := #v[{mask_vec}]",
                f"def e2DagNodes : Table e2Rank {n} {m} := #v[{dag_cells}]",
                f"def e2Plan : Plan e2Rank {n} {k} := ⟨#v[{plan_cells}], #v[{roots_vec}]⟩",
            ]
        )
        if tr["is_family"]:
            t = len(tr["rows_edges"])
            assump_vec = ", ".join(_lean_edges(p) for p, _ in tr["rows_edges"])
            goal_vec = ", ".join(_lean_edges(c) for _, c in tr["rows_edges"])
            lines.extend(
                [
                    f"def e2Family : Family e2Rank {n} {m} {t} :=",
                    f"  ⟨e2DagNodes, #v[{assump_vec}], #v[{goal_vec}]⟩",
                    '#eval IO.println s!"FAMILY_VERIFY:{Family.verify e2Mask e2Family e2Plan}"',
                ]
            )
            if check_pooled_also:
                lines.append(
                    '#eval IO.println s!"POOLED_CHECK:{check e2Mask e2Family.pooled e2Plan}"'
                )
        else:
            lines.extend(
                [
                    f"def e2DagProb : JCA.DAG.Problem e2Rank {n} {m} :=",
                    f"  ⟨e2DagNodes, {_lean_edges(tr['premise_edges'])}, {_lean_edges(tr['conclusion_edges'])}⟩",
                    '#eval IO.println s!"DAG_CHECK:{check e2Mask e2DagProb e2Plan}"',
                ]
            )
    return "\n".join(lines) + "\n"


_LEAN_TOK_RE = re.compile(
    r"\s*(?:([A-Za-z_][A-Za-z0-9_.]*)|(\d+)|([\(\)\[\],]))"
)


def parse_lean_solve_repr(text: str) -> tuple[str, list[tuple[tuple, tuple]] | None]:
    """Parse Lean's Repr string for JCA.Decision.Syntax.Result."""
    tokens: list[str] = []
    pos = 0
    s = text.strip()
    while pos < len(s):
        m = _LEAN_TOK_RE.match(s, pos)
        if not m:
            raise ValueError(f"unexpected Lean token at {pos}: {s[pos:pos+40]!r}")
        tok = m.group(1) or m.group(2) or m.group(3)
        tokens.append(tok)
        pos = m.end()

    idx = 0

    def peek() -> str | None:
        return tokens[idx] if idx < len(tokens) else None

    def pop(expected: str | None = None) -> str:
        nonlocal idx
        if idx >= len(tokens):
            raise ValueError(f"unexpected EOF in Lean Result (expected {expected!r})")
        tok = tokens[idx]
        if expected is not None and tok != expected:
            raise ValueError(f"expected {expected!r}, got {tok!r} at token {idx}")
        idx += 1
        return tok

    def parse_expr() -> tuple:
        if peek() == "(":
            pop("(")
            e = parse_expr()
            pop(")")
            return e
        head = pop()
        if head.endswith("Expr.var") or head == "var":
            return ("var", int(pop()))
        if head.endswith("Expr.app") or head == "app":
            sid = int(pop())
            pop("[")
            args: list[tuple] = []
            if peek() != "]":
                args.append(parse_expr())
                while peek() == ",":
                    pop(",")
                    args.append(parse_expr())
            pop("]")
            return ("app", sid, tuple(args))
        raise ValueError(f"unexpected Expr head {head!r}")

    def parse_pair() -> tuple[tuple, tuple]:
        pop("(")
        lhs = parse_expr()
        pop(",")
        rhs = parse_expr()
        pop(")")
        return (lhs, rhs)

    head = pop()
    if head.endswith(".invalid") or head == "invalid":
        if idx != len(tokens):
            raise ValueError(f"trailing tokens after invalid: {tokens[idx:]}")
        return "invalid", None
    if head.endswith(".no") or head == "no":
        if idx != len(tokens):
            raise ValueError(f"trailing tokens after no: {tokens[idx:]}")
        return "negative", None
    if head.endswith(".answer") or head == "answer":
        pop("[")
        eqs: list[tuple[tuple, tuple]] = []
        if peek() != "]":
            eqs.append(parse_pair())
            while peek() == ",":
                pop(",")
                eqs.append(parse_pair())
        pop("]")
        if idx != len(tokens):
            raise ValueError(f"trailing tokens after answer: {tokens[idx:]}")
        return "answer", eqs
    raise ValueError(f"unexpected Lean Result head {head!r}")


def decode_lean_answer_to_bodies(
    universal: list[bool], eqs: list[tuple[tuple, tuple]]
) -> list[tuple]:
    """Decode emitted equations from JCA.Decision.Syntax.Result.answer into full bodies."""
    n = len(universal)
    by_var: dict[int, tuple] = {}
    for lhs, rhs in eqs:
        if lhs[0] != "var":
            raise ValueError(f"Lean answer LHS is not a variable: {lhs!r}")
        vid = lhs[1]
        if not (0 <= vid < n) or universal[vid]:
            raise ValueError(f"Lean answer binds invalid/universal var {vid}")
        if vid in by_var:
            raise ValueError(f"Lean answer binds duplicate var {vid}")
        by_var[vid] = rhs
    bodies: list[tuple] = []
    for i in range(n):
        if universal[i]:
            bodies.append(("var", i))
        else:
            if i not in by_var:
                raise ValueError(f"Lean answer omits existential coordinate {i}")
            bodies.append(by_var[i])
    return bodies


def lean_env() -> dict[str, str]:
    env = dict(os.environ)
    elan_bin = str(Path.home() / ".elan" / "bin")
    path = env.get("PATH", "")
    if elan_bin not in path.split(os.pathsep):
        env["PATH"] = elan_bin + os.pathsep + path
    return env


def run_lean_script(
    script: str,
    *,
    lean_dir: Path = DEFAULT_LEAN_DIR,
    timeout_s: float = 30.0,
) -> dict[str, Any]:
    """Execute generated Lean script via `lake env lean --stdin` with wall-clock timeout.

    Runs in its own session so a budget timeout terminates both `lake` and its child
    `lean` process cleanly with no lingering orphans.
    """
    proc = subprocess.Popen(
        ["lake", "env", "lean", "--stdin"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        cwd=str(lean_dir),
        env=lean_env(),
        text=True,
        start_new_session=True,
    )
    try:
        stdout, stderr = proc.communicate(input=script, timeout=timeout_s)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        proc.communicate()
        return {
            "status": "limit",
            "stage": "lean_stdin",
            "budget_seconds": timeout_s,
        }
    if proc.returncode != 0:
        return {
            "status": "error",
            "returncode": proc.returncode,
            "stdout": stdout,
            "stderr": stderr,
        }

    out: dict[str, Any] = {"status": "ok"}
    for line in stdout.splitlines():
        line = line.strip()
        if line.startswith("SOLVE_RESULT:"):
            kind, eqs = parse_lean_solve_repr(line[len("SOLVE_RESULT:") :])
            out["solve_kind"] = kind
            out["solve_eqs"] = eqs
        elif line.startswith("DAG_CHECK:"):
            val = line[len("DAG_CHECK:") :].strip()
            if val not in ("true", "false"):
                raise ValueError(f"unexpected DAG_CHECK value: {val!r}")
            out["dag_check"] = val == "true"
        elif line.startswith("FAMILY_VERIFY:"):
            val = line[len("FAMILY_VERIFY:") :].strip()
            if val not in ("true", "false"):
                raise ValueError(f"unexpected FAMILY_VERIFY value: {val!r}")
            out["family_verify"] = val == "true"
        elif line.startswith("POOLED_CHECK:"):
            val = line[len("POOLED_CHECK:") :].strip()
            if val not in ("true", "false"):
                raise ValueError(f"unexpected POOLED_CHECK value: {val!r}")
            out["pooled_check"] = val == "true"
    return out


def lean_version_string(lean_dir: Path = DEFAULT_LEAN_DIR) -> str | None:
    try:
        proc = subprocess.run(
            ["lake", "env", "lean", "--version"],
            cwd=str(lean_dir),
            env=lean_env(),
            capture_output=True,
            text=True,
            timeout=15,
            check=False,
        )
        if proc.returncode == 0:
            return proc.stdout.strip().splitlines()[0]
    except (OSError, subprocess.TimeoutExpired):
        pass
    return None


# ---------------------------------------------------------------------------
# Solving and replaying one translated problem
# ---------------------------------------------------------------------------


def solve_and_replay_translated(
    tr: dict[str, Any],
    *,
    use_lean: bool = True,
    lean_dir: Path = DEFAULT_LEAN_DIR,
    timeout_s: float = 30.0,
) -> dict[str, Any]:
    """Propose via Python unify-and-ground (if applicable), dispatch unsettled/negative
    cases to Lean Problem.solve, validate independently in Python, and replay in Lean."""
    proposal_source = "python_unify_and_ground"
    bodies = propose_unify_and_ground(tr)
    plan_nodes: list[dict] | None = None
    plan_roots: list[int] | None = None
    py_val: dict[str, Any] | None = None

    if bodies is not None:
        plan_nodes, plan_roots = intern_strategy_dag(bodies)
        py_val = validate_witness_original(tr, plan_nodes, plan_roots)
        if not py_val["ok"]:
            # Unify-and-ground did not yield a valid strategy -> defer to Lean Problem.solve.
            bodies = None
            plan_nodes = None
            plan_roots = None
            py_val = None

    if not use_lean:
        if bodies is not None and py_val is not None and py_val["ok"]:
            return {
                "verdict": "witness",
                "proposal_source": proposal_source,
                "bodies": bodies,
                "plan_nodes": plan_nodes,
                "plan_roots": plan_roots,
                "python_validation": py_val,
                "lean_replay": None,
            }
        return {
            "verdict": "limit",
            "limit_stage": "python_unify_and_ground_unsettled_without_lean",
            "budget_seconds": timeout_s,
            "proposal_source": None,
            "python_validation": py_val,
            "lean_replay": None,
        }

    # Lean path: either verify proposed plan + compare with Problem.solve, OR solve with Lean first.
    if plan_nodes is not None and plan_roots is not None:
        script = generate_lean_script(
            tr, plan_nodes=plan_nodes, plan_roots=plan_roots, run_solve=True
        )
        lres = run_lean_script(script, lean_dir=lean_dir, timeout_s=timeout_s)
        if lres["status"] == "limit":
            return {
                "verdict": "limit",
                "limit_stage": lres["stage"],
                "budget_seconds": timeout_s,
                "proposal_source": proposal_source,
                "python_validation": py_val,
                "lean_replay": lres,
            }
        if lres["status"] != "ok":
            raise RuntimeError(f"{tr['id']}: Lean execution failed: {lres}")
        if lres.get("solve_kind") != "answer":
            raise RuntimeError(
                f"{tr['id']}: Lean Problem.solve disagreed with Python witness: "
                f"{lres.get('solve_kind')!r}"
            )
        replay_ok = (
            lres.get("family_verify") is True
            if tr["is_family"]
            else lres.get("dag_check") is True
        )
        if not replay_ok:
            raise RuntimeError(
                f"{tr['id']}: Lean DAG/Family replay rejected Python-validated witness: {lres}"
            )
        return {
            "verdict": "witness",
            "proposal_source": proposal_source,
            "bodies": bodies,
            "plan_nodes": plan_nodes,
            "plan_roots": plan_roots,
            "python_validation": py_val,
            "lean_replay": {
                "solve_kind": lres["solve_kind"],
                "dag_check": lres.get("dag_check"),
                "family_verify": lres.get("family_verify"),
            },
        }

    # Unsettled by Python: ask Lean Problem.solve first, sharing one per-instance
    # wall-clock deadline across solve and DAG/Family replay.
    deadline = time.monotonic() + timeout_s
    script_solve = generate_lean_script(tr, run_solve=True)
    lres = run_lean_script(script_solve, lean_dir=lean_dir, timeout_s=timeout_s)
    if lres["status"] == "limit":
        return {
            "verdict": "limit",
            "limit_stage": lres["stage"],
            "budget_seconds": timeout_s,
            "proposal_source": "lean_problem_solve",
            "python_validation": None,
            "lean_replay": lres,
        }
    if lres["status"] != "ok":
        raise RuntimeError(f"{tr['id']}: Lean Problem.solve failed: {lres}")

    sk = lres.get("solve_kind")
    if sk == "negative":
        return {
            "verdict": "negative",
            "decisive_check": "JCA.Decision.Syntax.Problem.solve == .no",
            "proposal_source": "lean_problem_solve",
            "python_validation": None,
            "lean_replay": {"solve_kind": "negative"},
        }
    if sk == "invalid":
        return {
            "verdict": "invalid",
            "decisive_check": "JCA.Decision.Syntax.Problem.solve == .invalid",
            "proposal_source": "lean_problem_solve",
            "python_validation": None,
            "lean_replay": {"solve_kind": "invalid"},
        }
    if sk != "answer":
        raise RuntimeError(f"{tr['id']}: unexpected Lean solve_kind {sk!r}")

    # Decode Lean's .answer into shared DAG, validate in Python, and replay through DAG/Family check.
    bodies = decode_lean_answer_to_bodies(tr["universal"], lres["solve_eqs"])
    plan_nodes, plan_roots = intern_strategy_dag(bodies)
    py_val = validate_witness_original(tr, plan_nodes, plan_roots)
    if not py_val["ok"]:
        raise RuntimeError(
            f"{tr['id']}: Python original-eq validator rejected Lean .answer: {py_val['errors']}"
        )
    remaining_s = deadline - time.monotonic()
    if remaining_s <= 0:
        return {
            "verdict": "limit",
            "limit_stage": "lean_dag_replay",
            "budget_seconds": timeout_s,
            "proposal_source": "lean_problem_solve",
            "python_validation": py_val,
            "lean_replay": {
                "status": "limit",
                "stage": "lean_dag_replay",
                "budget_seconds": timeout_s,
            },
        }
    script_check = generate_lean_script(
        tr, plan_nodes=plan_nodes, plan_roots=plan_roots, run_solve=False
    )
    lchk = run_lean_script(script_check, lean_dir=lean_dir, timeout_s=remaining_s)
    if lchk["status"] == "limit":
        return {
            "verdict": "limit",
            "limit_stage": "lean_dag_replay",
            "budget_seconds": timeout_s,
            "proposal_source": "lean_problem_solve",
            "python_validation": py_val,
            "lean_replay": lchk,
        }
    if lchk["status"] != "ok":
        raise RuntimeError(f"{tr['id']}: Lean DAG replay failed: {lchk}")
    replay_ok = (
        lchk.get("family_verify") is True
        if tr["is_family"]
        else lchk.get("dag_check") is True
    )
    if not replay_ok:
        raise RuntimeError(
            f"{tr['id']}: Lean DAG/Family replay rejected Lean .answer: {lchk}"
        )
    return {
        "verdict": "witness",
        "proposal_source": "lean_problem_solve",
        "bodies": bodies,
        "plan_nodes": plan_nodes,
        "plan_roots": plan_roots,
        "python_validation": py_val,
        "lean_replay": {
            "solve_kind": "answer",
            "dag_check": lchk.get("dag_check"),
            "family_verify": lchk.get("family_verify"),
        },
    }


def format_result_row(
    rec: dict,
    tr: dict[str, Any],
    solved: dict[str, Any] | None,
    stub_info: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Build one canonical results.jsonl row retaining exact E1 identity and maps."""
    base: dict[str, Any] = {
        "e2_search_schema_version": E2_SEARCH_SCHEMA_VERSION,
        "id": rec["id"],
        "program": rec["program"],
        "tier": rec["tier"],
        "scope": rec["scope"],
        "e1_eligibility": rec["eligibility"],
        "e2_qualification": tr["qualification"],
    }
    if not tr["qualified"]:
        base["verdict"] = "excluded"
        base["exclusion_reasons"] = tr["exclusion_reasons"]
        return base

    assert solved is not None
    sym_names = {s["id"]: s["symbol"] for s in tr["signature"]}
    var_names = {
        sv: f"{tr['vars'][lv]['label']}[{lv}]"
        for sv, lv in enumerate(tr["solver_to_local"])
    }

    base.update(
        {
            "verdict": solved["verdict"],
            "is_family": tr["is_family"],
            "anchor_pred_u_id": tr["anchor_pred_u_id"],
            "anchor_local_var": tr["anchor_local_var"],
            "proposal_source": solved.get("proposal_source"),
            "dimensions": {
                "n": tr["n_vars"],
                "m": tr["m_dag_nodes"],
                "q": tr["q_symbols"],
                "r": tr["r_max_arity"],
            },
            "coordinate_map": {
                "solver_to_local": tr["solver_to_local"],
                "local_to_solver": {
                    str(k): v for k, v in sorted(tr["local_to_solver"].items())
                },
                "universal": tr["universal"],
            },
            "symbol_arities": tr["arities"],
            "lean_replay": solved.get("lean_replay"),
        }
    )
    if stub_info is not None:
        base["stub_verification"] = stub_info

    if solved["verdict"] == "witness":
        py_val = solved["python_validation"]
        bodies = solved["bodies"]
        rendered_strategy = {
            var_names[i]: render_expr(bodies[i], sym_names, var_names)
            for i in range(tr["n_vars"])
        }
        rendered_eta = {
            var_names[i]: render_expr(
                py_val["ground_witness_eta"][i], sym_names, var_names
            )
            for i in range(tr["n_vars"])
        }
        witness_obj: dict[str, Any] = {
            "plan_nodes": solved["plan_nodes"],
            "plan_roots": solved["plan_roots"],
            "k_strategy_nodes": py_val["k_strategy_nodes"],
            "rendered_strategy": rendered_strategy,
            "rendered_ground_witness_eta": rendered_eta,
            "original_eq_validation": {
                "ok": py_val["ok"],
                "row_checks": py_val["row_checks"],
            },
        }
        if not tr["is_family"]:
            witness_obj["prop_certificate_bounds"] = {
                "L": py_val["depth_bound_L"],
                "M": py_val["inspections_bound_M"],
                "K": py_val["certificate_bound_K"],
                "within_bound": py_val["within_certificate_bound"],
            }
        base["witness"] = witness_obj
    elif solved["verdict"] == "negative":
        base["decisive_check"] = solved.get("decisive_check")
    elif solved["verdict"] == "limit":
        base["limit"] = {
            "stage": solved.get("limit_stage"),
            "budget_seconds": solved.get("budget_seconds"),
        }
    return base


# ---------------------------------------------------------------------------
# Synthetic control constructors & built-in control suite
# ---------------------------------------------------------------------------


def make_synthetic_translated(
    *,
    cid: str,
    arities: list[int],
    universal: list[bool],
    rows_exprs: list[tuple[list[tuple[tuple, tuple]], list[tuple[tuple, tuple]]]],
    sym_names: list[str] | None = None,
    is_family: bool = False,
) -> dict[str, Any]:
    """Build a translated problem dictionary directly from synthetic equations."""
    n = len(universal)
    interner = ExprDagInterner()

    rows_edges: list[tuple[list[tuple[int, int]], list[tuple[int, int]]]] = []
    pooled_prem_edges: list[tuple[int, int]] = []
    pooled_concl_edges: list[tuple[int, int]] = []
    pooled_prem_exprs: list[tuple[tuple, tuple]] = []
    pooled_concl_exprs: list[tuple[tuple, tuple]] = []
    for p_ex, c_ex in rows_exprs:
        pe = [(interner.intern(l), interner.intern(r)) for l, r in p_ex]
        ce = [(interner.intern(l), interner.intern(r)) for l, r in c_ex]
        rows_edges.append((pe, ce))
        pooled_prem_edges.extend(pe)
        pooled_concl_edges.extend(ce)
        pooled_prem_exprs.extend(p_ex)
        pooled_concl_exprs.extend(c_ex)
    nodes = interner.nodes

    first_nullary = next((i for i, a in enumerate(arities) if a == 0), None)
    names = sym_names or [f"s{i}" for i in range(len(arities))]
    sig = [
        {"id": i, "symbol": names[i], "arity": arities[i], "kind": "synthetic"}
        for i in range(len(arities))
    ]
    vs = [
        {
            "id": i,
            "orig_id": i,
            "kind": "VId",
            "raw": i,
            "sort": "type",
            "label": f"x{i}",
            "quant": "forall" if universal[i] else "exists",
            "is_outer_anchor": False,
        }
        for i in range(n)
    ]
    return {
        "id": cid,
        "qualified": True,
        "qualification": "synthetic_family" if is_family else "synthetic",
        "is_family": is_family,
        "e1_eligibility": "synthetic",
        "anchor_pred_u_id": None,
        "anchor_local_var": None,
        "n_vars": n,
        "m_dag_nodes": len(nodes),
        "q_symbols": len(arities),
        "r_max_arity": max(arities) if arities else 0,
        "arities": list(arities),
        "first_nullary_sid": first_nullary,
        "universal": list(universal),
        "local_to_solver": {i: i for i in range(n)},
        "solver_to_local": list(range(n)),
        "dag_nodes": nodes,
        "unfolded_nodes": unfold_dag(nodes, n, arities) if nodes else [],
        "premise_edges": pooled_prem_edges,
        "conclusion_edges": pooled_concl_edges,
        "premise_exprs": pooled_prem_exprs,
        "conclusion_exprs": pooled_concl_exprs,
        "rows_edges": rows_edges,
        "rows_exprs": rows_exprs,
        "signature": sig,
        "vars": vs,
    }


def make_permuted_binder_e1_record() -> dict:
    """Synthetic E1-schema record whose instance_prefix_effective permutes local IDs:
    raw_prefix = [exists [0], forall [1*], exists [2]] -> eff_prefix = [exists [1, 0, 2]]."""
    # Anchor var is local 1 (orig 20), preceded by stub/outer exists local 0 (orig 10),
    # followed by exists local 2 (orig 30).
    # Conclusion: local 0 = A, local 1 = F(local 0, local 2), local 2 = B.
    return {
        "e2_schema_version": 1,
        "corpus_rev": "synthetic",
        "id": "synthetic::item0:permuted_anchor::def",
        "program": "synthetic",
        "tier": "sprint",
        "item_ordinal": 0,
        "item_name": "permuted_anchor",
        "item_kind": "let",
        "loc": "synthetic:1",
        "scope": "definition",
        "standalone_typability_not_implied": False,
        "parent_branch_indices": [0],
        "unconditional_shape_branch_indices": [],
        "negative_branch_indices": [],
        "empty_conclusion_branch_indices": [],
        "parent_branch_counts": {
            "total": 2,
            "non_empty_concl": 1,
            "counted_positive": 1,
            "empty_concl": 0,
            "cfalse": 0,
            "stubs": 1,
            "unconditional_raw": 0,
            "unconditional_fo": 1,
            "unowned_positive_when_pred_u": 0,
        },
        "item_has_written": False,
        "item_has_rigid_written": False,
        "solver_has_written_arg": False,
        "vars": [
            {
                "id": 0,
                "orig_id": 10,
                "kind": "VId",
                "raw": 10,
                "sort": "type",
                "label": "t10",
                "quant": "exists",
                "is_outer_anchor": False,
            },
            {
                "id": 1,
                "orig_id": 20,
                "kind": "VId",
                "raw": 20,
                "sort": "type",
                "label": "t20",
                "quant": "forall",
                "is_outer_anchor": True,
            },
            {
                "id": 2,
                "orig_id": 30,
                "kind": "VId",
                "raw": 30,
                "sort": "type",
                "label": "t30",
                "quant": "exists",
                "is_outer_anchor": False,
            },
        ],
        "full_prefix_blocks": [
            {"quant": "exists", "vars": [10]},
            {"quant": "forall", "vars": [20]},
            {"quant": "exists", "vars": [30]},
        ],
        "instance_prefix_raw": [
            {"quant": "exists", "vars": [0]},
            {"quant": "forall", "vars": [1]},
            {"quant": "exists", "vars": [2]},
        ],
        "instance_prefix_effective": [
            {"quant": "exists", "vars": [1, 0, 2]},
        ],
        "prefix_metrics_raw": {"blocks": 3, "alternations": 2, "signature": "EAE"},
        "prefix_metrics_effective": {"blocks": 1, "alternations": 0, "signature": "E"},
        "signature": [
            {"id": 0, "symbol": "A", "arity": 0, "kind": "datatype"},
            {"id": 1, "symbol": "B", "arity": 0, "kind": "datatype"},
            {"id": 2, "symbol": "F", "arity": 2, "kind": "datatype"},
        ],
        "has_nullary_constant": True,
        "term_graph": [
            {"id": 0, "k": "var", "var": 0},
            {"id": 1, "k": "var", "var": 1},
            {"id": 2, "k": "var", "var": 2},
            {"id": 3, "k": "app", "symbol": 0, "args": []},
            {"id": 4, "k": "app", "symbol": 1, "args": []},
            {"id": 5, "k": "app", "symbol": 2, "args": [0, 2]},
        ],
        "premise_equations": [],
        "conclusion_equations": [
            {"lhs": 0, "rhs": 3, "lhs_sort": "type", "rhs_sort": "type"},
            {"lhs": 2, "rhs": 4, "lhs_sort": "type", "rhs_sort": "type"},
            {"lhs": 1, "rhs": 5, "lhs_sort": "type", "rhs_sort": "type"},
        ],
        "non_equation_atoms": {
            "prem": [{"k": "pred_u", "id": 99, "arg": 1}],
            "concl": [],
        },
        "unconditional_shape_branches": [],
        "negative_branches": [],
        "empty_conclusion_branches": [],
        "eligibility": "eligible_after_anchor_strip",
        "unsupported_reasons_strict": ["premise_predvaru_anchor"],
        "unsupported_reasons_after_anchor_strip": [],
    }


def run_controls(
    *,
    e1_records_by_id: dict[str, dict],
    use_lean: bool = True,
    lean_dir: Path = DEFAULT_LEAN_DIR,
    timeout_s: float = 30.0,
    budget_timeout_s: float = 1.0,
) -> list[dict[str, Any]]:
    """Run all positive, negative, unsupported, permutation, corruption, and budget controls."""
    controls: list[dict[str, Any]] = []
    a_c = ("app", 0, ())

    def f_app(x: tuple, y: tuple) -> tuple:
        return ("app", 1, (x, y))

    # 1. Direct positive (toplevel_pattern_hidden::item10:y::def) + root-swap negative control.
    y_rec = e1_records_by_id["toplevel_pattern_hidden::item10:y::def"]
    y_tr = classify_and_translate(y_rec)
    y_res = solve_and_replay_translated(
        y_tr, use_lean=use_lean, lean_dir=lean_dir, timeout_s=timeout_s
    )
    y_swap_py = None
    y_swap_lean = None
    y_k = None
    y_K = None
    y_ok = False
    if y_res["verdict"] == "witness":
        y_k = y_res["python_validation"]["k_strategy_nodes"]
        y_K = y_res["python_validation"]["certificate_bound_K"]
        swapped_roots = [y_res["plan_roots"][1], y_res["plan_roots"][0]]
        y_swap_py = validate_witness_original(y_tr, y_res["plan_nodes"], swapped_roots)
        if use_lean:
            sc = generate_lean_script(
                y_tr,
                plan_nodes=y_res["plan_nodes"],
                plan_roots=swapped_roots,
                run_solve=False,
            )
            y_swap_lean = run_lean_script(sc, lean_dir=lean_dir, timeout_s=timeout_s)
        y_ok = (
            y_k == 2
            and y_K == 20908
            and not y_swap_py["ok"]
            and (
                not use_lean
                or (
                    y_swap_lean is not None
                    and y_swap_lean.get("status") == "ok"
                    and y_swap_lean.get("dag_check") is False
                )
            )
        )
    controls.append(
        {
            "name": "direct_positive_y",
            "category": "positive",
            "status": "passed" if y_ok else "failed",
            "expected": "witness(k=2,K=20908); swapped_roots rejected",
            "verdict": y_res["verdict"],
            "k_strategy_nodes": y_k,
            "certificate_bound_K": y_K,
            "lean_replay": y_res["lean_replay"],
            "swapped_roots_python_ok": y_swap_py["ok"] if y_swap_py is not None else None,
            "swapped_roots_lean_dag_check": (
                y_swap_lean.get("dag_check") if y_swap_lean else None
            ),
            "passed": y_ok,
        }
    )

    # 2. Residual grounding consistency (compact_array::item11:of_array::def) + corruption.
    oa_rec = e1_records_by_id["compact_array::item11:of_array::def"]
    oa_tr = classify_and_translate(oa_rec)
    oa_res = solve_and_replay_translated(
        oa_tr, use_lean=use_lean, lean_dir=lean_dir, timeout_s=timeout_s
    )
    oa_corrupt_py = None
    oa_corrupt_lean = None
    oa_ok = False
    if oa_res["verdict"] == "witness":
        corrupt_bodies = list(oa_res["bodies"])
        corrupt_bodies[3] = ("app", 2, ())
        c_nodes, c_roots = intern_strategy_dag(corrupt_bodies)
        oa_corrupt_py = validate_witness_original(oa_tr, c_nodes, c_roots)
        if use_lean:
            sc = generate_lean_script(
                oa_tr, plan_nodes=c_nodes, plan_roots=c_roots, run_solve=False
            )
            oa_corrupt_lean = run_lean_script(sc, lean_dir=lean_dir, timeout_s=timeout_s)
        oa_ok = not oa_corrupt_py["ok"] and (
            not use_lean
            or (
                oa_corrupt_lean is not None
                and oa_corrupt_lean.get("status") == "ok"
                and oa_corrupt_lean.get("dag_check") is False
            )
        )
    controls.append(
        {
            "name": "residual_grounding_of_array",
            "category": "positive_and_corruption",
            "status": "passed" if oa_ok else "failed",
            "expected": "witness; corrupted free-var occurrence rejected",
            "verdict": oa_res["verdict"],
            "lean_replay": oa_res["lean_replay"],
            "corrupted_python_ok": (
                oa_corrupt_py["ok"] if oa_corrupt_py is not None else None
            ),
            "corrupted_lean_dag_check": (
                oa_corrupt_lean.get("dag_check") if oa_corrupt_lean else None
            ),
            "passed": oa_ok,
        }
    )

    # 3. Non-identity binder-order permutation control.
    perm_rec = make_permuted_binder_e1_record()
    perm_tr = classify_and_translate(perm_rec)
    perm_res = solve_and_replay_translated(
        perm_tr, use_lean=use_lean, lean_dir=lean_dir, timeout_s=timeout_s
    )
    perm_ok = (
        perm_tr["qualified"]
        and perm_tr["solver_to_local"] == [1, 0, 2]
        and perm_res["verdict"] == "witness"
    )
    controls.append(
        {
            "name": "binder_permutation_non_identity",
            "category": "translation_invariant",
            "status": "passed" if perm_ok else "failed",
            "expected": "solver_to_local=[1,0,2] (non-identity), witness validated",
            "solver_to_local": perm_tr["solver_to_local"],
            "verdict": perm_res["verdict"],
            "lean_replay": perm_res["lean_replay"],
            "passed": perm_ok,
        }
    )

    # 4. Binder-order projection pair (Demo.early / Demo.late; StrategyExamples cannot_project / copy).
    early_tr = make_synthetic_translated(
        cid="control::early_projection",
        arities=[0, 2],
        universal=[True, False, True],
        rows_exprs=[([( ("var", 0), f_app(("var", 2), a_c) )], [( ("var", 1), ("var", 2) )])],
        sym_names=["a", "f"],
    )
    # Illegal candidate: y := v (mentions later universal 2).
    illegal_nodes, illegal_roots = intern_strategy_dag([("var", 0), ("var", 2), ("var", 2)])
    early_bad_py = validate_witness_original(early_tr, illegal_nodes, illegal_roots)
    if use_lean:
        sc = generate_lean_script(
            early_tr, plan_nodes=illegal_nodes, plan_roots=illegal_roots, run_solve=False
        )
        early_bad_lean = run_lean_script(sc, lean_dir=lean_dir, timeout_s=timeout_s)
        early_res = solve_and_replay_translated(
            early_tr, use_lean=True, lean_dir=lean_dir, timeout_s=timeout_s
        )
        early_ok = (
            not early_bad_py["ok"]
            and early_res["verdict"] == "negative"
            and early_bad_lean.get("status") == "ok"
            and early_bad_lean.get("dag_check") is False
        )
        controls.append(
            {
                "name": "projection_early_negative",
                "category": "impossible_projection",
                "status": "passed" if early_ok else "failed",
                "expected": "negative (Lean .no) and late-var candidate rejected",
                "verdict": early_res["verdict"],
                "lean_replay": early_res["lean_replay"],
                "late_ref_python_ok": early_bad_py["ok"],
                "late_ref_lean_dag_check": early_bad_lean.get("dag_check"),
                "passed": early_ok,
            }
        )
    else:
        controls.append(
            {
                "name": "projection_early_negative",
                "category": "impossible_projection",
                "status": "skipped",
                "skip_reason": "requires --lean-replay for Problem.solve .no verdict",
                "expected": "negative (Lean .no) and late-var candidate rejected",
                "verdict": None,
                "lean_replay": None,
                "late_ref_python_ok": early_bad_py["ok"],
                "late_ref_lean_dag_check": None,
                "passed": None,
            }
        )

    # Lean-solved controls: execute only under --lean-replay; record explicitly as skipped otherwise.
    lean_only_specs = [
        (
            "projection_late_positive",
            "positive",
            "witness (y = v) via Lean Problem.solve + JCA.DAG.check",
            "witness",
            make_synthetic_translated(
                cid="control::late_projection",
                arities=[0, 2],
                universal=[True, True, False],
                rows_exprs=[
                    ([(("var", 0), f_app(("var", 1), a_c))], [(("var", 2), ("var", 1))])
                ],
                sym_names=["a", "f"],
            ),
        ),
        (
            "generator_expansion_proper",
            "positive",
            "witness (y=h, z=f(r,a)) via Lean Problem.solve + JCA.DAG.check",
            "witness",
            make_synthetic_translated(
                cid="control::proper_subterm",
                arities=[0, 2],
                universal=[True, False, True, False],
                rows_exprs=[
                    (
                        [(("var", 0), f_app(("var", 2), f_app(("var", 2), a_c)))],
                        [(("var", 1), f_app(("var", 2), ("var", 3)))],
                    )
                ],
                sym_names=["a", "f"],
            ),
        ),
        (
            "output_testing_positive",
            "positive",
            "witness (y=f(h,h)) via Lean Problem.solve + JCA.DAG.check",
            "witness",
            make_synthetic_translated(
                cid="control::tests_output",
                arities=[0, 2],
                universal=[True, False],
                rows_exprs=[([(("var", 1), f_app(a_c, a_c))], [(("var", 0), a_c)])],
                sym_names=["a", "f"],
            ),
        ),
        (
            "occurs_clash_negative",
            "negative",
            "negative (Lean .no)",
            "negative",
            make_synthetic_translated(
                cid="control::occurs_clash",
                arities=[0, 2],
                universal=[True, False],
                rows_exprs=[
                    (
                        [(("var", 1), f_app(a_c, a_c))],
                        [(("var", 0), f_app(("var", 0), a_c))],
                    )
                ],
                sym_names=["a", "f"],
            ),
        ),
        (
            "clashing_premise_negative",
            "negative",
            "negative (Lean .no)",
            "negative",
            make_synthetic_translated(
                cid="control::clashing_premise",
                arities=[0, 2],
                universal=[True, False],
                rows_exprs=[([(a_c, f_app(a_c, a_c))], [(("var", 1), a_c)])],
                sym_names=["a", "f"],
            ),
        ),
    ]
    for cname, cat, exp_desc, exp_verdict, spec_tr in lean_only_specs:
        if use_lean:
            res = solve_and_replay_translated(
                spec_tr, use_lean=True, lean_dir=lean_dir, timeout_s=timeout_s
            )
            ok = res["verdict"] == exp_verdict
            controls.append(
                {
                    "name": cname,
                    "category": cat,
                    "status": "passed" if ok else "failed",
                    "expected": exp_desc,
                    "verdict": res["verdict"],
                    "lean_replay": res["lean_replay"],
                    "passed": ok,
                }
            )
        else:
            controls.append(
                {
                    "name": cname,
                    "category": cat,
                    "status": "skipped",
                    "skip_reason": "requires --lean-replay for Lean Problem.solve",
                    "expected": exp_desc,
                    "verdict": None,
                    "lean_replay": None,
                    "passed": None,
                }
            )

    expose_tr = make_synthetic_translated(
        cid="control::expose_free_input",
        arities=[0, 2],
        universal=[False, True],
        rows_exprs=[([], [(("var", 0), ("var", 1))])],
        sym_names=["a", "f"],
    )
    # Candidate d=a has unifiable conclusion (h=a) under empty premise, yet fails entailment!
    unent_nodes, unent_roots = intern_strategy_dag([a_c, ("var", 1)])
    unent_py = validate_witness_original(expose_tr, unent_nodes, unent_roots)
    if use_lean:
        expose_res = solve_and_replay_translated(
            expose_tr, use_lean=True, lean_dir=lean_dir, timeout_s=timeout_s
        )
        sc = generate_lean_script(
            expose_tr, plan_nodes=unent_nodes, plan_roots=unent_roots, run_solve=False
        )
        unent_lean = run_lean_script(sc, lean_dir=lean_dir, timeout_s=timeout_s)
        exp_ok = (
            not unent_py["ok"]
            and expose_res["verdict"] == "negative"
            and unent_lean.get("status") == "ok"
            and unent_lean.get("dag_check") is False
        )
        controls.append(
            {
                "name": "expose_free_input_negative",
                "category": "negative_and_entailment",
                "status": "passed" if exp_ok else "failed",
                "expected": "negative (Lean .no); unentailed d=a candidate rejected",
                "verdict": expose_res["verdict"],
                "lean_replay": expose_res["lean_replay"],
                "unentailed_python_ok": unent_py["ok"],
                "unentailed_lean_dag_check": unent_lean.get("dag_check"),
                "passed": exp_ok,
            }
        )
    else:
        controls.append(
            {
                "name": "expose_free_input_negative",
                "category": "negative_and_entailment",
                "status": "skipped",
                "skip_reason": "requires --lean-replay for Problem.solve .no verdict",
                "expected": "negative (Lean .no); unentailed d=a candidate rejected",
                "verdict": None,
                "lean_replay": None,
                "unentailed_python_ok": unent_py["ok"],
                "unentailed_lean_dag_check": None,
                "passed": None,
            }
        )

    # 7. JCA.DAG.Controls.borrow two-row family negative control.
    borrow_tr = make_synthetic_translated(
        cid="control::two_row_borrow",
        arities=[0, 2],
        universal=[True],
        rows_exprs=[
            ([(("var", 0), a_c)], []),
            ([], [(("var", 0), a_c)]),
        ],
        sym_names=["a", "f"],
        is_family=True,
    )
    id_nodes, id_roots = intern_strategy_dag([("var", 0)])
    borrow_py = validate_witness_original(borrow_tr, id_nodes, id_roots)
    borrow_lean = None
    if use_lean:
        sc = generate_lean_script(
            borrow_tr,
            plan_nodes=id_nodes,
            plan_roots=id_roots,
            run_solve=False,
            check_pooled_also=True,
        )
        borrow_lean = run_lean_script(sc, lean_dir=lean_dir, timeout_s=timeout_s)
    borrow_ok = not borrow_py["ok"] and (
        not use_lean
        or (
            borrow_lean is not None
            and borrow_lean.get("status") == "ok"
            and borrow_lean.get("pooled_check") is True
            and borrow_lean.get("family_verify") is False
        )
    )
    controls.append(
        {
            "name": "two_row_borrow_negative",
            "category": "two_row_family_control",
            "status": "passed" if borrow_ok else "failed",
            "expected": "pooled check true, Family.verify false, Python validator false",
            "python_ok": borrow_py["ok"],
            "lean_family_verify": (
                borrow_lean.get("family_verify") if borrow_lean else None
            ),
            "lean_pooled_check": (
                borrow_lean.get("pooled_check") if borrow_lean else None
            ),
            "passed": borrow_ok,
        }
    )

    # 8. Real-corpus unsupported-input controls.
    for cname, rid, expected_reason in [
        (
            "unsupported_corpus_distinct",
            "compare_term_indices::item9:distinct::cond3",
            "negative_cfalse_branch",
        ),
        (
            "unsupported_corpus_loop",
            "diverging_result::item0:loop::def",
            "recursive_or_so_pred_concl",
        ),
        (
            "unsupported_corpus_alien_subterm",
            "constructor_value_bounds::item7:checked::def",
            "alien_subterm",
        ),
        (
            "unsupported_corpus_component",
            "impossible_maximum::item3:safe::comp2",
            "component_scope_not_standalone",
        ),
    ]:
        utr = classify_and_translate(e1_records_by_id[rid])
        u_ok = (
            not utr["qualified"]
            and expected_reason in utr.get("exclusion_reasons", [])
        )
        controls.append(
            {
                "name": cname,
                "category": "unsupported_input",
                "status": "passed" if u_ok else "failed",
                "record_id": rid,
                "expected": f"excluded containing {expected_reason}",
                "verdict": "excluded" if not utr["qualified"] else "unexpected_qualified",
                "exclusion_reasons": utr.get("exclusion_reasons", []),
                "passed": u_ok,
            }
        )

    # 9. Malformed Lean Problem (.invalid: missing nullary constant).
    if use_lean:
        malformed_script = "\n".join(
            [
                "import JCA.Decision",
                "open JCA.Decision.Syntax",
                'def badProb : JCA.Decision.Syntax.Problem := ⟨[1, 2], [], [], []⟩',
                '#eval IO.println s!"SOLVE_RESULT:{(reprStr badProb.solve).replace "\\n" " "}"',
            ]
        ) + "\n"
        mres = run_lean_script(malformed_script, lean_dir=lean_dir, timeout_s=timeout_s)
        m_ok = mres["status"] == "ok" and mres.get("solve_kind") == "invalid"
        controls.append(
            {
                "name": "malformed_missing_constant_invalid",
                "category": "unsupported_input",
                "status": "passed" if m_ok else "failed",
                "expected": "Lean Problem.solve == .invalid",
                "verdict": mres.get("solve_kind"),
                "passed": m_ok,
            }
        )
    else:
        controls.append(
            {
                "name": "malformed_missing_constant_invalid",
                "category": "unsupported_input",
                "status": "skipped",
                "skip_reason": "requires --lean-replay for Lean Problem.solve",
                "expected": "Lean Problem.solve == .invalid",
                "verdict": None,
                "passed": None,
            }
        )

    # 10. Budget-stop undecided control:
    budget_tr = make_synthetic_translated(
        cid="control::budget_stop_output_testing",
        arities=[0, 2],
        universal=[True, False, True],
        rows_exprs=[
            (
                [(("var", 0), f_app(("var", 2), a_c)), (("var", 1), ("var", 1))],
                [(("var", 1), ("var", 2))],
            )
        ],
        sym_names=["a", "f"],
    )
    if use_lean:
        b_res = solve_and_replay_translated(
            budget_tr, use_lean=True, lean_dir=lean_dir, timeout_s=budget_timeout_s
        )
        b_ok = b_res["verdict"] == "limit"
        controls.append(
            {
                "name": "budget_stop_output_testing",
                "category": "budget_limit",
                "status": "passed" if b_ok else "failed",
                "expected": f"limit (undecided) under {budget_timeout_s}s timeout, never negative",
                "verdict": b_res["verdict"],
                "limit_stage": b_res.get("limit_stage"),
                "budget_seconds": budget_timeout_s,
                "passed": b_ok,
            }
        )
    else:
        controls.append(
            {
                "name": "budget_stop_output_testing",
                "category": "budget_limit",
                "status": "skipped",
                "skip_reason": "requires --lean-replay for Lean subprocess timeout",
                "expected": f"limit (undecided) under {budget_timeout_s}s timeout, never negative",
                "verdict": None,
                "limit_stage": None,
                "budget_seconds": budget_timeout_s,
                "passed": None,
            }
        )

    return controls


# ---------------------------------------------------------------------------
# Disk replay (--replay-only) and README / summary generation
# ---------------------------------------------------------------------------


def replay_saved_results(
    *,
    e1_dir: Path = DEFAULT_E1_DIR,
    out_dir: Path = DEFAULT_OUT_DIR,
    manifest_path: Path = cs.PINNED_MANIFEST,
    examples_dir: Path | None = None,
    use_lean: bool = False,
    lean_dir: Path = DEFAULT_LEAN_DIR,
    timeout_s: float = 30.0,
    verify_pin: bool = False,
    expected_jsonl_sha256: str | tuple[str, ...] | None = PINNED_E1_EXPORTS,
    verify_stubs: bool = False,
    probe_bin: Path = cs.DEFAULT_PROBE_BIN,
) -> dict[str, Any]:
    """Read saved results.jsonl back from disk, verify 1-to-1 E1 reconciliation,
    enforce the strict four-way verdict partition, validate every saved witness and
    verdict-specific evidence, and reconcile against summary.json."""
    e1 = load_and_reconcile_e1(
        e1_dir=e1_dir,
        manifest_path=manifest_path,
        examples_dir=examples_dir,
        verify_pin=verify_pin,
        expected_jsonl_sha256=expected_jsonl_sha256,
    )
    e1_records = e1["records"]
    saved_path = out_dir / "results.jsonl"
    saved_rows = [
        json.loads(line)
        for line in saved_path.read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]
    if len(saved_rows) != len(e1_records):
        raise ValueError(
            f"results.jsonl has {len(saved_rows)} rows != E1 {len(e1_records)}"
        )
    if [r["id"] for r in saved_rows] != [r["id"] for r in e1_records]:
        raise ValueError("results.jsonl ID sequence diverges from E1 JSONL order")

    translated_list, stub_checks, stub_source = translate_export(e1, verify_stubs, probe_bin)

    valid_verdicts = {"witness", "negative", "limit", "excluded"}
    replayed = 0
    verdict_counts: Counter[str] = Counter()
    qual_counts: Counter[str] = Counter()
    for rec, tr, row in zip(e1_records, translated_list, saved_rows):
        verdict = row.get("verdict")
        if verdict not in valid_verdicts:
            raise ValueError(
                f"{rec['id']}: unknown saved verdict {verdict!r} (expected one of {sorted(valid_verdicts)})"
            )
        if row.get("e2_qualification") != tr["qualification"]:
            raise ValueError(
                f"{rec['id']}: saved qualification {row.get('e2_qualification')!r} != {tr['qualification']!r}"
            )
        if row.get("e1_eligibility") != rec["eligibility"]:
            raise ValueError(f"{rec['id']}: saved e1_eligibility mismatch")

        verdict_counts[verdict] += 1
        qual_counts[tr["qualification"]] += 1

        if not tr["qualified"]:
            if verdict != "excluded":
                raise ValueError(
                    f"{rec['id']}: unqualified record has non-excluded verdict {verdict!r}"
                )
            if not isinstance(row.get("exclusion_reasons"), list) or not row["exclusion_reasons"]:
                raise ValueError(f"{rec['id']}: excluded row lacks exclusion_reasons")
            continue

        # Qualified record cannot be excluded.
        if verdict == "excluded":
            raise ValueError(f"{rec['id']}: saved excluded but classifier qualified it")
        if verdict == "witness":
            w = row.get("witness")
            if not isinstance(w, dict):
                raise ValueError(f"{rec['id']}: witness verdict lacks witness payload")
            py_val = validate_witness_original(tr, w["plan_nodes"], w["plan_roots"])
            if not py_val["ok"]:
                raise ValueError(
                    f"{rec['id']}: disk replay Python validation failed: {py_val['errors']}"
                )
            if use_lean:
                sc = generate_lean_script(
                    tr,
                    plan_nodes=w["plan_nodes"],
                    plan_roots=w["plan_roots"],
                    run_solve=False,
                )
                lres = run_lean_script(sc, lean_dir=lean_dir, timeout_s=timeout_s)
                ok = (
                    lres.get("family_verify") is True
                    if tr["is_family"]
                    else lres.get("dag_check") is True
                )
                if lres["status"] != "ok" or not ok:
                    raise ValueError(
                        f"{rec['id']}: disk replay Lean check failed: {lres}"
                    )
            replayed += 1
        elif verdict == "negative":
            if row.get("decisive_check") != "JCA.Decision.Syntax.Problem.solve == .no":
                raise ValueError(
                    f"{rec['id']}: negative verdict lacks Lean Problem.solve == .no decisive_check"
                )
            if use_lean:
                sc = generate_lean_script(tr, run_solve=True)
                lres = run_lean_script(sc, lean_dir=lean_dir, timeout_s=timeout_s)
                if lres["status"] != "ok" or lres.get("solve_kind") != "negative":
                    raise ValueError(
                        f"{rec['id']}: disk replay Lean negative verification failed: {lres}"
                    )
        elif verdict == "limit":
            lim = row.get("limit")
            if not isinstance(lim, dict) or not lim.get("stage") or lim.get("budget_seconds") is None:
                raise ValueError(f"{rec['id']}: limit verdict lacks stage/budget_seconds")

    # Reconcile saved verdict and qualification totals with summary.json when present.
    summary_path = out_dir / "summary.json"
    if summary_path.is_file():
        saved_summary = json.loads(summary_path.read_text(encoding="utf-8"))
        expected_verdicts = {
            k: verdict_counts.get(k, 0) for k in ("excluded", "limit", "negative", "witness")
        }
        if saved_summary.get("verdicts") != expected_verdicts:
            raise ValueError(
                f"summary.json verdicts {saved_summary.get('verdicts')} != replayed {expected_verdicts}"
            )
        if saved_summary.get("e2_qualification_counts") != dict(sorted(qual_counts.items())):
            raise ValueError(
                f"summary.json e2_qualification_counts {saved_summary.get('e2_qualification_counts')} "
                f"!= replayed {dict(sorted(qual_counts.items()))}"
            )

    return {
        "rows_checked": len(saved_rows),
        "witnesses_replayed": replayed,
        "verdict_counts": dict(sorted(verdict_counts.items())),
        "lean_replayed": use_lean,
        "stub_source": stub_source,
        "stubs_verified": stub_source != "unchecked",
        "stubs_checked": sum(c["observed_stub_count"] for c in stub_checks.values()),
    }


def render_readme(
    summary: dict,
    provenance: dict,
    controls: list[dict],
    out_dir: Path = DEFAULT_OUT_DIR,
) -> str:
    """Render the README of `out_dir`, whose links are relative to that directory."""
    # Provenance records the export relative to the repository root.
    e1_link = Path(os.path.relpath(ROOT / provenance["e1_jsonl_path"], out_dir)).as_posix()
    vc = summary["verdicts"]
    e1c = summary["e1_eligibility_counts"]
    e2c = summary["e2_qualification_counts"]
    vbq = summary["verdicts_by_qualification"]
    one_imp = summary["one_implication_certificate_stats"]
    two_row = summary["two_row_family_stats"]
    ctrl_sum = summary["controls"]

    one_witness_ids = set(one_imp.get("witness_ids", []))
    one_limit_ids = list(one_imp.get("limit_ids", []))
    two_witness_ids = set(two_row.get("witness_ids", []))
    two_limit_ids = list(two_row.get("limit_ids", []))

    lean_note = (
        "confirmed by both `JCA.Decision.Syntax.Problem.solve` and `JCA.DAG.check` on E1's original `term_graph`"
        if provenance["lean_replayed"] and one_imp["all_lean_dag_checked"]
        else "validated in Python (Lean replay not run or incomplete in this invocation)"
    )
    two_lean_note = (
        "verified by `JCA.DAG.Family.verify` directly on E1's shared two-row graph and confirmed by `JCA.Decision.Syntax.Problem.solve` on the folded problem"
        if provenance["lean_replayed"] and two_row["all_lean_family_verified"]
        else "validated in Python against both original branches (Lean replay not run or incomplete in this invocation)"
    )
    stub_note = (
        f"`{provenance.get('stub_source', 'ShapeProbe.exe')}` confirmed all {provenance['stubs_verified_count']} omitted instantiation stubs use the exact same `pred_u` ID applied to a fresh existential variable (`src/Infer.ml` `constr_gen_letrec`, corroborated by `revert_uni` in `src/search/TermAbd.ml`)."
        if provenance["stubs_verified"]
        else "Omitted instantiation-stub verification via `ShapeProbe.exe` was not enabled in this invocation (`--verify-stubs`)."
    )

    # Derive named findings strictly from actual witness/limit IDs so a budget stop
    # never produces a false certificate claim.
    expected_two_row_ids = {
        "liquid_simplex_step_2::item15:snd::cond2",
        "liquid_simplex_step_2a::item15:snd::cond2",
        "mutual_recursion_eval::item18:snd::cond2",
        "mutual_recursion_eval_docs::item18:snd::cond2",
        "mutual_simple_recursion_eval::item10:snd::cond2",
        "non_outsidein_rx::item3:rx::cond2",
    }
    if two_witness_ids == expected_two_row_ids and not two_limit_ids:
        two_row_named = (
            "five copies of `snd` plus `non_outsidein_rx::item3:rx::cond2`, "
            "the only qualifying corpus rows with non-empty pattern-match premises "
            "and universal variables in the $\\exists^*\\forall^*$ fragment of "
            "`JCA.Decision.Active.blocks_iff`"
        )
    else:
        parts_tr: list[str] = []
        if two_witness_ids:
            parts_tr.append(
                "witnessed: " + ", ".join(f"`{rid}`" for rid in sorted(two_witness_ids))
            )
        if two_limit_ids:
            parts_tr.append(
                "budget-stopped (`limit`): "
                + ", ".join(f"`{rid}`" for rid in sorted(two_limit_ids))
            )
        two_row_named = "; ".join(parts_tr) if parts_tr else "no witnesses recorded"

    if "diverging_result::item1:diverge::def" in one_witness_ids:
        diverge_note = (
            " Note that `diverging_result::item1:diverge::def` has a checked finite-tree "
            "JCAQP certificate even though InvarGenT rejects the program post-solve by "
            "the ML value restriction, which lies outside the first-order constraint language."
        )
    elif "diverging_result::item1:diverge::def" in one_limit_ids:
        diverge_note = (
            " `diverging_result::item1:diverge::def` hit the per-instance budget (`limit`) "
            "in this run and therefore remains undecided."
        )
    else:
        diverge_note = ""

    one_limit_note = (
        f" ({len(one_limit_ids)} budget-stopped: "
        + ", ".join(f"`{rid}`" for rid in sorted(one_limit_ids))
        + ")"
        if one_limit_ids
        else ""
    )

    lines = [
        "# Certificate search over the E1 one-implication export (FSCD E2)",
        "",
        "This directory holds the committed results, controls, and provenance for FSCD E2 (#689), "
        f"run over E1's 189 exported records in [`{e1_link}`]({quote(e1_link)}) "
        f"at corpus revision `{provenance['corpus_rev']}`.",
        "",
        "## Regeneration and provenance",
        "",
        "```sh",
        provenance["regeneration_command"],
        "python3 -B bench/test_certificate_search.py --probe-bin _build/default/src/ShapeProbe.exe",
        "```",
        "",
        f"- **Corpus revision**: `{provenance['corpus_rev']}`",
        f"- **Manifest**: `{provenance['manifest_path']}` (Git blob `{provenance['manifest_git_blob']}`, SHA-256 `{provenance['manifest_sha256']}`)",
        f"- **E1 JSONL**: `{provenance['e1_jsonl_path']}` (SHA-256 `{provenance['e1_jsonl_sha256']}`)",
        f"- **Lean toolchain**: `{provenance['toolchain']['lean'] or 'not run'}`",
        f"- **Python**: `{provenance['toolchain']['python']}`",
        f"- **Per-instance Lean timeout**: `{provenance['budget_policy']['instance_timeout_seconds']} s` (shared across solve and replay; a budget stop yields `limit`, never `negative`).",
        "",
        "## Comparison of `one.tex` with `lean/JCA/Decision/` and `lean/JCA/DAG/`",
        "",
        "- **Same semantic predicate (`JCA.HasPrefixAnswer`):** `lem:strategy`, `prop:certificate`, and `prop:three-block` in `jca/paper/sections/one.tex` match `JCA.Decision.Syntax.Problem.solve_correct` / `answer_iff` (`lean/JCA/Decision/Interface.lean`), `JCA.Decision.run_iff` (`Inputs.lean`), `JCA.Decision.one_iff` (`One.lean`), and `JCA.DAG.certificate` (`lean/JCA/DAG/Certificate.lean`).",
        "- **Representation:** `JCA.Decision` operates on unfolded `Expr` terms with pivot-based tree unification (`JCA.Decision.unify`, `JCA.Decision.identities`, `JCA.Decision.verify_iff`). `prop:certificate` and `JCA.DAG.check` (`lean/JCA/DAG/Check.lean`) operate directly on shared pointer DAGs (`JCA.DAG.Problem`, `JCA.DAG.Plan`) via $N^2$-pair saturation without unfolding.",
        "- **Dispatch and certificate bound:** `JCA.Decision.run` dispatches on `JCA.Decision.Active.inputTest U D` to `JCA.Decision.Active.solve` (`JCA.Decision.Active.attempt`, complete for three-block $\\exists^*\\forall^*\\exists^*$ via `JCA.Decision.Active.blocks_iff` and monadic signatures via `JCA.Decision.Active.monadic_iff`, then `JCA.Decision.Active.guess`), and otherwise to height-bounded search `JCA.Decision.one` up to `depthBound n m = (2n + m)(n + 1)`. Every one-implication witness is verified against #683's exact bound `K = M + n + (Mr + n)(M + n + 1)` (`L = (2n + m)(n + 1)`, `M = 2nL + m`) with `m = len(term_graph)` matching `JCA.DAG.certificate` (`lean/JCA/DAG/Certificate.lean:30-33`) and `r` the maximum arity of the full signature.",
        "- **Two-row common-witness verification:** For the pure type-only single-case matches, E1 exports one shared `term_graph` of `m` nodes covering both `⊤ ⇒ C₀` and `D ⇒ C₁`, yielding a `JCA.DAG.Family rank n m 2` representing the two-row family (`F.Represents D C`) over a nontrivial finite signature (`Alphabet rank`) with full-signature arity bound `∀ g, rank g ≤ r`. Accepting `JCA.DAG.Family.verify u F B = true` (`lean/JCA/DAG/Common.lean:57`) for a plan of `k` nodes satisfies the reverse implication of `JCA.DAG.Family.certificate` (`Common.lean:78-80`) with bound `K' = max k (n * volume r (jointDepth n m 2))`, establishing `JCA.Common (universal u) D C` and hence `JCA.HasPrefixAnswer (universal u) D C` via `JCA.Common.ordinary` (`lean/JCA/Certificate/Common.lean:26`), with no new Lean proof and no one-implication `prop:certificate` size claim.",
        "- **Semantic bridge for anchor-stripped positive witnesses:** On an unannotated non-recursive item (`src/Infer.ml` `constr_gen_letrec`), stripping the single outermost bare-variable predicate anchor $\\chi(t_0)$ moves $t_0$ into the leading existential block as a datum. Given a checked term strategy $(d, B)$ whose ground value for $t_0$ is $d_0$, interpreting the non-recursive predicate $\\chi$ as the singleton $\\{d_0\\}$ (equivalently the scheme constraint $t_0 \\doteq d_0$) satisfies the omitted existential instantiation stub $\\exists a.\\ \\chi(a)$ at $a := d_0$. On each guarded branch $\\forall t_0.\\ \\chi(t_0) \\Rightarrow Q_{\\mathrm{rest}}.(D_i \\Rightarrow C_i)$, $\\chi(t_0)$ fixes $t_0 = d_0$: the strategy's consistency witness activates $\\chi(t_0)$ and $D_i[d, B]$ together, and every assignment satisfying $\\chi(t_0) \\land D_i[d, B]$ satisfies $C_i[d, B]$ by relevance of $(d, B)$.",
        "",
        "## Reconciliation to E1 (189 records)",
        "",
        "| E1 eligibility | E1 count | E2 qualification | Checked witness | Justified negative | Limit (undecided) | Excluded |",
        "|---|---:|---|---:|---:|---:|---:|",
        f"| `eligible_direct_strict` | {e1c.get('eligible_direct_strict', 0)} | `direct_strict` (`prop:certificate`) | {vbq.get('direct_strict', {}).get('witness', 0)} | {vbq.get('direct_strict', {}).get('negative', 0)} | {vbq.get('direct_strict', {}).get('limit', 0)} | 0 |",
        f"| `eligible_after_anchor_strip` | {e1c.get('eligible_after_anchor_strip', 0)} | `anchor_stripped` (`prop:certificate`) | {vbq.get('anchor_stripped', {}).get('witness', 0)} | {vbq.get('anchor_stripped', {}).get('negative', 0)} | {vbq.get('anchor_stripped', {}).get('limit', 0)} | 0 |",
        f"| `requires_translation` | {e1c.get('requires_translation', 0)} | `two_row_data_shape` (`Family.verify`) | {vbq.get('two_row_data_shape', {}).get('witness', 0)} | {vbq.get('two_row_data_shape', {}).get('negative', 0)} | {vbq.get('two_row_data_shape', {}).get('limit', 0)} | 0 |",
        f"| `requires_translation` (other) | (incl. above) | `excluded` | 0 | 0 | 0 | {e2c.get('excluded', 0)} |",
        f"| **Total** | **{summary['total_records']}** | | **{vc.get('witness', 0)}** | **{vc.get('negative', 0)}** | **{vc.get('limit', 0)}** | **{vc.get('excluded', 0)}** |",
        "",
        "### Key findings",
        "",
        f"- **One-implication rows (`direct_strict`: {e2c.get('direct_strict', 0)}, `anchor_stripped`: {e2c.get('anchor_stripped', 0)}):** "
        f"{one_imp['count']} checked witnesses{one_limit_note} ({one_imp['total_coordinates']} coordinates, {one_imp['total_conclusion_equations']} conclusion equations across {one_imp['distinct_programs']} programs), "
        f"all empty-premise $\\exists^*$ instances solved by unifying the conclusion equations and grounding residuals, {lean_note}, "
        f"with shared strategy DAG sizes `k` in `{one_imp['k_min']}..{one_imp['k_max']}` versus `prop:certificate` bounds `K` in `{one_imp['K_min']}..{one_imp['K_max']}` (`all_within_K = {one_imp['all_within_K']}`).",
        f"- **Two-row data-shape single-case matches (`two_row_data_shape`: {e2c.get('two_row_data_shape', 0)}):** "
        f"{two_row['count']} checked witnesses across {two_row['distinct_programs']} programs ({two_row_named}), "
        f"{two_lean_note} (`k` in `{two_row['k_min']}..{two_row['k_max']}`).",
        f"- **Anchor-strip semantics and omitted stubs:** {stub_note}{diverge_note}",
        f"- **Excluded rows ({e2c.get('excluded', 0)}):** 163 multi-sort/alien records (157 `alien_atom`/`non_type_sort_vars`, 6 `alien_subterm` without `alien_atom`, 2 `non_type_equality`, including both `component` records) plus 8 pure-type records with non-JCAQP obligations (2 recursive `PredVarU` conclusions, 2 negative `CFalse` + empty-conclusion branches, 4 `Extype` existential packages).",
        "",
        "## Controls (separate from corpus totals)",
        "",
        f"Executed {ctrl_sum['executed']} of {ctrl_sum['total']} controls in [`controls.json`](controls.json): "
        f"{ctrl_sum['passed']} passed, {len(ctrl_sum['failed'])} failed, {ctrl_sum['skipped']} skipped "
        "(covering positive, residual-grounding corruption, non-identity binder permutation, impossible projection `Demo.early` vs `Demo.late`, generator expansion `Demo.proper`, output-testing `Demo.testsOutput`, occurs-check and premise clashes, free-input exposure / unentailed candidate rejection, `Controls.borrow` two-row pooling vs `Family.verify`, real-corpus unsupported inputs, malformed `.invalid` input, and output-testing subprocess budget-stop `limit`).",
        "",
    ]
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Main CLI
# ---------------------------------------------------------------------------


def resolve_probe_bin(args: argparse.Namespace) -> Path:
    """The probe a run executes: the built one only when `--probe-bin` is absent, as in E1.

    An explicit empty value is kept, so the probe's `is_file` check refuses it.
    """
    if args.probe_bin is None:
        return cs.DEFAULT_PROBE_BIN.resolve()
    return Path(args.probe_bin).resolve()


def _limit_words(flag: str, value: float) -> list[str]:
    """Words that parse back to exactly this time limit."""
    return [flag, repr(value).removesuffix(".0")]


def _build_regen_command(args: argparse.Namespace, stub_source: str) -> str:
    """Replay from the repository root with the inputs this run read.

    A path override is recorded, resolved, when it differs from its default and the run
    read it; the Lean directory is read only under `--lean-replay`. An explicit
    `--examples-dir` is always recorded, since its absence selects the pinned fixtures.
    An explicit `--probe-bin` is recorded, even at the default path as in E1, when the
    legacy stub check ran it, and is then never rebuilt. `lake build` runs in the Lean
    directory the replay reads.
    """
    probe_override = stub_source == "ShapeProbe.exe" and args.probe_bin is not None
    lean_dir = Path(args.lean_dir).resolve()
    lean_override = args.lean_replay and lean_dir != DEFAULT_LEAN_DIR.resolve()
    parts: list[str] = []
    if stub_source == "ShapeProbe.exe" and not probe_override:
        parts.append("dune build src/ShapeProbe.exe")
    if args.lean_replay:
        lean_cd = shlex.quote(str(lean_dir)) if lean_override else "lean"
        parts.append(f"(cd {lean_cd} && lake build)")
    cmd = ["python3", "bench/certificate_search.py"]
    if args.verify_pin:
        cmd.append("--verify-pin")
    if args.allow_unpinned:
        cmd.append("--allow-unpinned")
    for flag, value, default in [
        ("--e1-dir", args.e1_dir, DEFAULT_E1_DIR),
        ("--out-dir", args.out_dir, DEFAULT_OUT_DIR),
        ("--manifest", args.manifest, cs.PINNED_MANIFEST),
    ]:
        if Path(value).resolve() != Path(default).resolve():
            cmd.extend([flag, str(Path(value).resolve())])
    examples_dir = cs.resolve_examples_dir(args)
    if examples_dir is not None:
        cmd.extend(["--examples-dir", str(examples_dir)])
    if lean_override:
        cmd.extend(["--lean-dir", str(lean_dir)])
    if probe_override:
        cmd.extend(["--probe-bin", str(resolve_probe_bin(args))])
    if args.verify_stubs:
        cmd.append("--verify-stubs")
    if args.lean_replay:
        cmd.append("--lean-replay")
    cmd.extend(_limit_words("--instance-timeout", args.instance_timeout))
    if args.budget_control_timeout != 1.0:
        cmd.extend(_limit_words("--budget-control-timeout", args.budget_control_timeout))
    parts.append(shlex.join(cmd))
    return " && ".join(parts)


def run_all(args: argparse.Namespace) -> dict[str, Any]:
    e1_dir = Path(args.e1_dir).resolve()
    out_dir = Path(args.out_dir).resolve()
    manifest_path = Path(args.manifest).resolve()
    examples_dir = cs.resolve_examples_dir(args)
    lean_dir = Path(args.lean_dir).resolve()
    probe_bin = resolve_probe_bin(args)

    if args.replay_only:
        res = replay_saved_results(
            e1_dir=e1_dir,
            out_dir=out_dir,
            manifest_path=manifest_path,
            examples_dir=examples_dir,
            use_lean=args.lean_replay,
            lean_dir=lean_dir,
            timeout_s=args.instance_timeout,
            verify_pin=args.verify_pin,
            expected_jsonl_sha256=(
                None if args.allow_unpinned else PINNED_E1_EXPORTS
            ),
            verify_stubs=args.verify_stubs,
            probe_bin=probe_bin,
        )
        print(json.dumps(res, indent=2, sort_keys=True))
        return res

    e1 = load_and_reconcile_e1(
        e1_dir=e1_dir,
        manifest_path=manifest_path,
        examples_dir=examples_dir,
        verify_pin=args.verify_pin,
        expected_jsonl_sha256=(
            None if args.allow_unpinned else PINNED_E1_EXPORTS
        ),
    )
    records = e1["records"]
    records_by_id = {r["id"]: r for r in records}

    translated, stub_checks, stub_source = translate_export(e1, args.verify_stubs, probe_bin)

    result_rows: list[dict[str, Any]] = []
    for rec, tr in zip(records, translated):
        if not tr["qualified"]:
            result_rows.append(format_result_row(rec, tr, None))
            continue
        solved = solve_and_replay_translated(
            tr,
            use_lean=args.lean_replay,
            lean_dir=lean_dir,
            timeout_s=args.instance_timeout,
        )
        result_rows.append(
            format_result_row(rec, tr, solved, stub_checks.get(rec["id"]))
        )

    controls = run_controls(
        e1_records_by_id=records_by_id,
        use_lean=args.lean_replay,
        lean_dir=lean_dir,
        timeout_s=args.instance_timeout,
        budget_timeout_s=args.budget_control_timeout,
    )
    failed_controls = [c["name"] for c in controls if c.get("status") == "failed"]
    if failed_controls:
        raise RuntimeError(f"control(s) failed: {failed_controls}")
    executed_controls = [c for c in controls if c.get("status") != "skipped"]
    skipped_controls = [c for c in controls if c.get("status") == "skipped"]

    # Build summary reconciling both E1 (1/11/177) and E2 (1/11/6/171).
    verdict_counts = dict(sorted(Counter(r["verdict"] for r in result_rows).items()))
    e1_elig_counts = dict(
        sorted(Counter(r["e1_eligibility"] for r in result_rows).items())
    )
    e2_qual_counts = dict(
        sorted(Counter(r["e2_qualification"] for r in result_rows).items())
    )
    verdicts_by_qual: dict[str, dict[str, int]] = {}
    for qual in sorted(e2_qual_counts):
        verdicts_by_qual[qual] = dict(
            sorted(
                Counter(
                    r["verdict"]
                    for r in result_rows
                    if r["e2_qualification"] == qual
                ).items()
            )
        )

    excl_reason_counts: Counter[str] = Counter()
    for r in result_rows:
        if r["verdict"] == "excluded":
            for reason in r["exclusion_reasons"]:
                excl_reason_counts[reason] += 1

    one_imp_rows = [
        r
        for r in result_rows
        if r["verdict"] == "witness" and not r["is_family"]
    ]
    one_imp_limit_ids = [
        r["id"]
        for r in result_rows
        if r["verdict"] == "limit" and not r.get("is_family", False)
    ]
    two_row_rows = [
        r
        for r in result_rows
        if r["verdict"] == "witness" and r["is_family"]
    ]
    two_row_limit_ids = [
        r["id"]
        for r in result_rows
        if r["verdict"] == "limit" and r.get("is_family", False)
    ]

    summary = {
        "e2_search_schema_version": E2_SEARCH_SCHEMA_VERSION,
        "total_records": len(result_rows),
        "manifest_programs_reconciled": len(e1["manifest_rows"]),
        "e1_eligibility_counts": e1_elig_counts,
        "e2_qualification_counts": e2_qual_counts,
        "verdicts": {
            "witness": verdict_counts.get("witness", 0),
            "negative": verdict_counts.get("negative", 0),
            "limit": verdict_counts.get("limit", 0),
            "excluded": verdict_counts.get("excluded", 0),
        },
        "verdicts_by_qualification": verdicts_by_qual,
        "exclusion_reason_counts": dict(sorted(excl_reason_counts.items())),
        "one_implication_certificate_stats": {
            "count": len(one_imp_rows),
            "witness_ids": [r["id"] for r in one_imp_rows],
            "limit_ids": one_imp_limit_ids,
            "total_coordinates": sum(r["dimensions"]["n"] for r in one_imp_rows),
            "total_conclusion_equations": sum(
                r["witness"]["original_eq_validation"]["row_checks"][0]["conclusion_eqs"]
                for r in one_imp_rows
            ),
            "distinct_programs": len({r["program"] for r in one_imp_rows}),
            "k_min": min(
                (r["witness"]["k_strategy_nodes"] for r in one_imp_rows), default=0
            ),
            "k_max": max(
                (r["witness"]["k_strategy_nodes"] for r in one_imp_rows), default=0
            ),
            "K_min": min(
                (
                    r["witness"]["prop_certificate_bounds"]["K"]
                    for r in one_imp_rows
                ),
                default=0,
            ),
            "K_max": max(
                (
                    r["witness"]["prop_certificate_bounds"]["K"]
                    for r in one_imp_rows
                ),
                default=0,
            ),
            "all_within_K": bool(one_imp_rows)
            and all(
                r["witness"]["prop_certificate_bounds"]["within_bound"]
                for r in one_imp_rows
            ),
            "all_lean_dag_checked": bool(one_imp_rows)
            and all(
                r["lean_replay"] is not None
                and r["lean_replay"].get("dag_check") is True
                for r in one_imp_rows
            ),
        },
        "two_row_family_stats": {
            "count": len(two_row_rows),
            "witness_ids": [r["id"] for r in two_row_rows],
            "limit_ids": two_row_limit_ids,
            "distinct_programs": len({r["program"] for r in two_row_rows}),
            "k_min": min(
                (r["witness"]["k_strategy_nodes"] for r in two_row_rows), default=0
            ),
            "k_max": max(
                (r["witness"]["k_strategy_nodes"] for r in two_row_rows), default=0
            ),
            "all_lean_family_verified": bool(two_row_rows)
            and all(
                r["lean_replay"] is not None
                and r["lean_replay"].get("family_verify") is True
                for r in two_row_rows
            ),
        },
        "controls": {
            "total": len(controls),
            "executed": len(executed_controls),
            "passed": sum(1 for c in executed_controls if c.get("status") == "passed"),
            "skipped": len(skipped_controls),
            "failed": failed_controls,
        },
    }

    provenance = {
        "corpus_rev": e1["e1_provenance"]["corpus_rev"],
        "manifest_path": os.path.relpath(manifest_path, ROOT),
        "manifest_git_blob": e1["e1_provenance"]["manifest_git_blob"],
        "manifest_sha256": e1["manifest_sha256"],
        "e1_jsonl_path": os.path.relpath(e1_dir / "e2_one_implication.jsonl", ROOT),
        "e1_jsonl_sha256": e1["e1_jsonl_sha256"],
        "pin_verified": args.verify_pin,
        "allow_unpinned": args.allow_unpinned,
        "stub_source": stub_source,
        "stubs_verified": stub_source != "unchecked",
        "stubs_verified_count": sum(c["observed_stub_count"] for c in stub_checks.values()),
        "lean_replayed": args.lean_replay,
        "budget_policy": {
            "instance_timeout_seconds": args.instance_timeout,
            "budget_control_timeout_seconds": args.budget_control_timeout,
            "scope": "per_instance_shared_across_solve_and_replay",
            "timeout_verdict": "limit",
        },
        "toolchain": {
            "python": sys.version.split()[0],
            "lean": lean_version_string(lean_dir) if args.lean_replay else None,
        },
        "regeneration_command": _build_regen_command(args, stub_source),
    }

    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "results.jsonl").write_text(
        "".join(canonical_json(r) + "\n" for r in result_rows), encoding="utf-8"
    )
    (out_dir / "controls.json").write_text(
        json.dumps(controls, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    (out_dir / "summary.json").write_text(
        json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    (out_dir / "provenance.json").write_text(
        json.dumps(provenance, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    (out_dir / "README.md").write_text(
        render_readme(summary, provenance, controls, out_dir), encoding="utf-8"
    )
    return summary


def _time_limit(raw: str) -> float:
    """A positive finite number of seconds.

    A negative limit would stop every Lean run, and each would be recorded as `limit`, which
    reads as a real budget stop.
    """
    try:
        value = float(raw)
    except ValueError:
        value = math.nan
    if not (math.isfinite(value) and value > 0):
        raise argparse.ArgumentTypeError(f"not a positive finite number of seconds: {raw!r}")
    return value


def build_arg_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(description="FSCD E2 certificate search & Lean replay")
    p.add_argument("--e1-dir", default=str(DEFAULT_E1_DIR))
    p.add_argument("--out-dir", default=str(DEFAULT_OUT_DIR))
    p.add_argument("--manifest", default=str(cs.PINNED_MANIFEST))
    cs.add_examples_dir_argument(p)
    p.add_argument("--lean-dir", default=str(DEFAULT_LEAN_DIR))
    p.add_argument("--probe-bin",
                   help="Use a prebuilt ShapeProbe.exe for --verify-stubs (default: the built one).")
    p.add_argument("--verify-pin", action="store_true")
    p.add_argument("--allow-unpinned", action="store_true")
    p.add_argument("--verify-stubs", action="store_true",
                   help="Probe the legacy E1 pin. Schema 2 always checks omitted_stubs offline.")
    p.add_argument("--lean-replay", action="store_true")
    p.add_argument("--replay-only", action="store_true")
    p.add_argument("--instance-timeout", type=_time_limit, default=30.0)
    p.add_argument("--budget-control-timeout", type=_time_limit, default=1.0)
    return p


def main(argv: list[str] | None = None) -> int:
    args = build_arg_parser().parse_args(argv)
    summary = run_all(args)
    if not args.replay_only:
        print(json.dumps(summary, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

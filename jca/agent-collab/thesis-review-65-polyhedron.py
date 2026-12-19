"""Construct and independently check Review 65 polyhedra and lifted realizations.

Historical review 65 (`thesis-review-65.py`) decides whether one affine recursive
field admits a rational polyhedral typing via a scalar spectral and tail test,
without constructing a polyhedron or checking caller inclusion, field closure,
or guards.  This companion script:

1. Loads `thesis-review-65.py` unchanged and captures all 16 historical cases
   dynamically by wrapping `covers` during `examples()`.
2. Implements a constructive Tier 1-3 scalar nonnegative realization synthesizer
   and the Review 65 synchronized-span lifted-system builder (`S_ij = span{(F^n v_j, A^n u)}`),
   with an explicitly stated scope boundary and explicit reporting of out-of-scope
   positive cases.
3. Emits compact shared-slack public rational polyhedra (`H F_e = A_e H`,
   `B = D H`, `U = H V`) for concrete unbounded, lineality, and two-field families,
   and cross-checks exact public projection where compact.
4. Verifies every constructed certificate with a standalone exact rational SMT
   (`z3` `QF_LRA`) and pure-`Fraction` checker that never calls `covers`,
   `recurrence`, `analyse`, or any constructor internals, and computes public
   child obligations directly from the field matrices `F_e`.
5. Demonstrates isolated face and witness perturbations that break each required
   obligation one at a time, and keeps the safe-but-untypable increasing-margin
   example strictly separate from out-of-scope uncertified positive cases.

--verify-dump reads the two nonempty certificate maps in a UTF-8 JSON dump.
Each entry supplies its own problem and certificate, with rational coefficients
encoded as strings. Duplicate keys are ambiguous and rejected. Replay ignores
the ledger and other report metadata. It checks the entries present without
reconstructing the historical case list or running synthesis.
"""

from __future__ import annotations

import argparse
from collections import deque
from dataclasses import dataclass
from fractions import Fraction
import importlib.util
import json
from math import comb, lcm
from pathlib import Path
import sys
from typing import Iterable, Sequence

import sympy as sp
import z3

HERE = Path(__file__).resolve().parent
HISTORICAL_SCRIPT = HERE / "thesis-review-65.py"


# ---------------------------------------------------------------------------
# Exact rational linear algebra helpers (pure Fraction, independent of Z3/sympy)
# ---------------------------------------------------------------------------


def to_fraction(value) -> Fraction:
    """Convert an exact rational value to Fraction; reject floats and booleans."""
    if isinstance(value, bool):
        raise TypeError(f"Expected exact rational, got bool: {value!r}")
    if isinstance(value, Fraction):
        return value
    if isinstance(value, int):
        return Fraction(value)
    if isinstance(value, sp.Integer):
        return Fraction(int(value))
    if isinstance(value, sp.Rational):
        return Fraction(int(value.p), int(value.q))
    raise TypeError(f"Inexact or unsupported coefficient type {type(value).__name__}: {value!r}")


def vec_to_fracs(vec: Sequence) -> tuple[Fraction, ...]:
    """Convert a 1D vector or 1-column / 1-row sympy Matrix to a tuple of Fractions."""
    if isinstance(vec, sp.MatrixBase):
        if vec.rows == 1:
            return tuple(to_fraction(vec[0, j]) for j in range(vec.cols))
        if vec.cols == 1:
            return tuple(to_fraction(vec[i, 0]) for i in range(vec.rows))
        raise ValueError(f"Expected 1D matrix, got {vec.rows}x{vec.cols}")
    return tuple(to_fraction(x) for x in vec)


def mat_to_fracs(mat) -> tuple[tuple[Fraction, ...], ...]:
    """Convert a 2D sequence or sympy Matrix to a rectangular tuple of Fractions."""
    if isinstance(mat, sp.MatrixBase):
        return tuple(
            tuple(to_fraction(mat[i, j]) for j in range(mat.cols))
            for i in range(mat.rows)
        )
    rows = tuple(tuple(to_fraction(x) for x in row) for row in mat)
    if rows:
        width = len(rows[0])
        for row in rows:
            if len(row) != width:
                raise ValueError(f"Ragged matrix row of length {len(row)} != {width}")
    return rows


def frac_mat_mul(
    a: tuple[tuple[Fraction, ...], ...],
    b: tuple[tuple[Fraction, ...], ...],
) -> tuple[tuple[Fraction, ...], ...]:
    if not a:
        return ()
    if not b:
        if len(a[0]) != 0:
            raise ValueError(f"Incompatible matrix shapes {len(a)}x{len(a[0])} and 0x0")
        return tuple(() for _ in a)
    m, k = len(a), len(a[0])
    k2, n = len(b), len(b[0])
    if k != k2:
        raise ValueError(f"Incompatible matrix shapes {m}x{k} and {k2}x{n}")
    return tuple(
        tuple(sum((a[i][t] * b[t][j] for t in range(k)), Fraction(0)) for j in range(n))
        for i in range(m)
    )


def frac_mat_vec(
    a: tuple[tuple[Fraction, ...], ...],
    v: tuple[Fraction, ...],
) -> tuple[Fraction, ...]:
    if not a:
        return ()
    k = len(a[0])
    if k != len(v):
        raise ValueError(f"Incompatible matrix-vector shapes {len(a)}x{k} and {len(v)}")
    return tuple(sum((row[j] * v[j] for j in range(k)), Fraction(0)) for row in a)


def frac_dot(u: tuple[Fraction, ...], v: tuple[Fraction, ...]) -> Fraction:
    if len(u) != len(v):
        raise ValueError(f"Incompatible vector lengths {len(u)} and {len(v)}")
    return sum((x * y for x, y in zip(u, v)), Fraction(0))


def frac_is_nonneg_mat(m: tuple[tuple[Fraction, ...], ...]) -> bool:
    return all(x >= 0 for row in m for x in row)


def frac_is_nonneg_vec(v: tuple[Fraction, ...]) -> bool:
    return all(x >= 0 for x in v)


def cols_to_mat(cols: Sequence[tuple[Fraction, ...]], rows_count: int) -> tuple[tuple[Fraction, ...], ...]:
    for col in cols:
        if len(col) != rows_count:
            raise ValueError(f"Column length {len(col)} != {rows_count}")
    return tuple(tuple(col[i] for col in cols) for i in range(rows_count))


def fmt_frac(q: Fraction) -> str:
    return str(q.numerator) if q.denominator == 1 else f"{q.numerator}/{q.denominator}"


def fmt_vec(v: Sequence[Fraction]) -> list[str]:
    return [fmt_frac(x) for x in v]


def fmt_mat(m: Sequence[Sequence[Fraction]]) -> list[list[str]]:
    return [fmt_vec(row) for row in m]


# ---------------------------------------------------------------------------
# Problem and certificate data structures
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Problem:
    """Homogeneous polyhedral coverage instance (single- or multi-field)."""

    name: str
    fields: tuple[tuple[tuple[Fraction, ...], ...], ...]
    guards: tuple[tuple[Fraction, ...], ...]
    bases: tuple[tuple[Fraction, ...], ...]
    rays: tuple[tuple[Fraction, ...], ...] = ()
    mode: str = "affine"  # "affine" (last coord is invariant lambda) or "cone"
    coord_names: tuple[str, ...] = ()
    caller_hrep: tuple[tuple[Fraction, ...], ...] | None = None

    @property
    def dim(self) -> int:
        return len(self.fields[0])

    @property
    def generators(self) -> tuple[tuple[Fraction, ...], ...]:
        return self.bases + self.rays


@dataclass(frozen=True)
class PublicCertificate:
    """Explicit public rational polyhedron H x >= 0, with optional shared-slack witnesses."""

    H: tuple[tuple[Fraction, ...], ...]
    transitions: tuple[tuple[tuple[Fraction, ...], ...], ...] | None = None
    guard_weights: tuple[tuple[Fraction, ...], ...] | None = None
    caller_openings: tuple[tuple[Fraction, ...], ...] | None = None


@dataclass(frozen=True)
class LiftedCertificate:
    """Review 65 lifted cone {(x, w) : E (x, w) = 0, w[k] >= 0 for k in nonneg_indices}."""

    equalities: tuple[tuple[Fraction, ...], ...]
    n_public: int
    n_aux: int
    nonneg_indices: tuple[int, ...]
    caller_witnesses: tuple[tuple[Fraction, ...], ...]  # one per generator in bases + rays
    field_witness_maps: tuple[tuple[tuple[Fraction, ...], ...], ...]  # one M_e per field


@dataclass(frozen=True)
class CheckResult:
    """Structured per-obligation result returned by the independent checker."""

    ok: bool
    obligations: dict[str, tuple[str, dict | None]]

    def failed_names(self) -> list[str]:
        return [name for name, (status, _) in self.obligations.items() if status != "pass"]


# ---------------------------------------------------------------------------
# Independent exact checker (pure Fraction + Z3 QF_LRA; zero dependency on
# `thesis-review-65.py` or on any constructor)
# ---------------------------------------------------------------------------


def _z3_rat(q: Fraction) -> z3.RatNumRef:
    return z3.RatVal(q.numerator, q.denominator)


def _z3_lin(row: Sequence[Fraction], variables: Sequence[z3.ArithRef]) -> z3.ArithRef:
    terms = [_z3_rat(c) * v for c, v in zip(row, variables) if c != 0]
    if not terms:
        return z3.RealVal(0)
    return z3.Sum(*terms) if len(terms) > 1 else terms[0]


def _model_frac(model: z3.ModelRef, var: z3.ArithRef) -> Fraction:
    val = model.eval(var, model_completion=True)
    if z3.is_rational_value(val):
        return Fraction(val.numerator_as_long(), val.denominator_as_long())
    if z3.is_int_value(val):
        return Fraction(val.as_long())
    raise RuntimeError(f"Unexpected non-rational Z3 model value: {val!r}")


def _validate_problem(problem: Problem) -> Problem:
    """Validate shapes and normalize every numeric coefficient through `to_fraction`."""
    if problem.mode not in ("affine", "cone"):
        raise ValueError(f"Unknown mode {problem.mode!r}")
    if not problem.fields:
        raise ValueError("Problem must have at least one field")
    norm_fields = tuple(mat_to_fracs(field) for field in problem.fields)
    dim = len(norm_fields[0])
    if dim == 0:
        raise ValueError("Problem dimension must be positive")
    for idx, field in enumerate(norm_fields):
        if len(field) != dim or any(len(row) != dim for row in field):
            raise ValueError(f"Field {idx} is not {dim}x{dim}")
        if problem.mode == "affine":
            expected_last = tuple(Fraction(1 if j == dim - 1 else 0) for j in range(dim))
            if field[-1] != expected_last:
                raise ValueError(f"Affine field {idx} last row is {field[-1]}, expected {expected_last}")
    if not problem.guards:
        raise ValueError("Problem must have at least one guard")
    norm_guards = tuple(vec_to_fracs(g) for g in problem.guards)
    for idx, guard in enumerate(norm_guards):
        if len(guard) != dim:
            raise ValueError(f"Guard {idx} has length {len(guard)} != {dim}")
    if not problem.bases:
        raise ValueError("Problem must have at least one base/generator")
    norm_bases = tuple(vec_to_fracs(b) for b in problem.bases)
    for idx, base in enumerate(norm_bases):
        if len(base) != dim:
            raise ValueError(f"Base {idx} has length {len(base)} != {dim}")
        if problem.mode == "affine" and base[-1] != 1:
            raise ValueError(f"Affine base {idx} has height {base[-1]} != 1")
    norm_rays = tuple(vec_to_fracs(r) for r in problem.rays)
    for idx, ray in enumerate(norm_rays):
        if len(ray) != dim:
            raise ValueError(f"Ray {idx} has length {len(ray)} != {dim}")
        if problem.mode == "affine" and ray[-1] != 0:
            raise ValueError(f"Affine ray {idx} has height {ray[-1]} != 0")
    norm_caller_hrep = None
    if problem.caller_hrep is not None:
        norm_caller_hrep = tuple(vec_to_fracs(row) for row in problem.caller_hrep)
        for idx, row in enumerate(norm_caller_hrep):
            if len(row) != dim:
                raise ValueError(f"Caller H-rep row {idx} has length {len(row)} != {dim}")
    return Problem(
        name=problem.name,
        fields=norm_fields,
        guards=norm_guards,
        bases=norm_bases,
        rays=norm_rays,
        mode=problem.mode,
        coord_names=tuple(problem.coord_names),
        caller_hrep=norm_caller_hrep,
    )


def _check_caller_hv_equivalence(problem: Problem) -> tuple[str, dict | None]:
    """Verify exact equivalence V(C) == H(C) when `problem.caller_hrep` is supplied.

    Checks V(C) <= H(C) in exact Fraction arithmetic and H(C) <= V(C) via exact
    Z3 LRA quantifier elimination (at both height 1 and height 0 in affine mode).
    """
    assert problem.caller_hrep is not None
    dim = problem.dim
    errors: list[str] = []
    for j, base in enumerate(problem.bases):
        for r_idx, row in enumerate(problem.caller_hrep):
            if frac_dot(row, base) < 0:
                errors.append(f"base[{j}] violates caller_hrep[{r_idx}]")
    for m, ray in enumerate(problem.rays):
        for r_idx, row in enumerate(problem.caller_hrep):
            if frac_dot(row, ray) < 0:
                errors.append(f"ray[{m}] violates caller_hrep[{r_idx}]")
    if errors:
        return "fail", {"errors": errors}

    xs = [z3.Real(f"hv_x_{j}") for j in range(dim)]
    lam = [z3.Real(f"hv_lam_{j}") for j in range(len(problem.bases))]
    mu = [z3.Real(f"hv_mu_{m}") for m in range(len(problem.rays))]

    # Height-1 (or cone) inclusion H(C) <= V(C).
    v_clauses: list[z3.BoolRef] = [v >= 0 for v in lam] + [v >= 0 for v in mu]
    if problem.mode == "affine":
        v_clauses.append(z3.Sum(*lam) == 1 if len(lam) > 1 else lam[0] == 1)
    for coord in range(dim):
        terms = [
            _z3_rat(problem.bases[j][coord]) * lam[j]
            for j in range(len(problem.bases))
            if problem.bases[j][coord] != 0
        ]
        terms += [
            _z3_rat(problem.rays[m][coord]) * mu[m]
            for m in range(len(problem.rays))
            if problem.rays[m][coord] != 0
        ]
        rhs = z3.Sum(*terms) if len(terms) > 1 else (terms[0] if terms else z3.RealVal(0))
        v_clauses.append(xs[coord] == rhs)
    qvars = lam + mu
    solver = z3.SolverFor("LRA")
    if problem.mode == "affine":
        solver.add(xs[-1] == 1)
    for row in problem.caller_hrep:
        solver.add(_z3_lin(row, xs) >= 0)
    solver.add(z3.ForAll(qvars, z3.Not(z3.And(*v_clauses))))
    verdict = solver.check()
    if verdict == z3.sat:
        model = solver.model()
        pt = [_model_frac(model, v) for v in xs]
        return "fail", {"slice": "height1" if problem.mode == "affine" else "cone", "uncovered_hrep_point": fmt_vec(pt)}
    if verdict != z3.unsat:
        raise RuntimeError(f"Z3 LRA returned {verdict} on caller H/V equivalence")

    # Height-0 recession inclusion H_rec(C) <= cone(rays) in affine mode.
    if problem.mode == "affine":
        r_solver = z3.SolverFor("LRA")
        r_solver.add(xs[-1] == 0)
        for row in problem.caller_hrep:
            r_solver.add(_z3_lin(row, xs) >= 0)
        if mu:
            r_clauses: list[z3.BoolRef] = [v >= 0 for v in mu]
            for coord in range(dim):
                terms = [
                    _z3_rat(problem.rays[m][coord]) * mu[m]
                    for m in range(len(problem.rays))
                    if problem.rays[m][coord] != 0
                ]
                rhs = z3.Sum(*terms) if len(terms) > 1 else (terms[0] if terms else z3.RealVal(0))
                r_clauses.append(xs[coord] == rhs)
            r_solver.add(z3.ForAll(mu, z3.Not(z3.And(*r_clauses))))
        else:
            r_solver.add(z3.Or(*[v != 0 for v in xs]))
        r_verdict = r_solver.check()
        if r_verdict == z3.sat:
            model = r_solver.model()
            direction = [_model_frac(model, v) for v in xs]
            return "fail", {"slice": "height0", "uncovered_hrep_direction": fmt_vec(direction)}
        if r_verdict != z3.unsat:
            raise RuntimeError(f"Z3 LRA returned {r_verdict} on caller H/V recession equivalence")

    return "pass", None


def _solve_unsat(constraints: Iterable[z3.BoolRef]) -> tuple[str, z3.ModelRef | None]:
    """Run exact QF_LRA; treat anything other than sat/unsat (e.g. unknown) as error."""
    solver = z3.SolverFor("QF_LRA")
    for c in constraints:
        solver.add(c)
    verdict = solver.check()
    if verdict == z3.unsat:
        return "unsat", None
    if verdict == z3.sat:
        return "sat", solver.model()
    raise RuntimeError(f"Z3 QF_LRA returned {verdict} (treated as failure)")


def check_public_certificate(problem: Problem, cert: PublicCertificate) -> CheckResult:
    """Independently verify a public polyhedron H x >= 0 and optional shared-slack witnesses.

    Every public implication is checked directly against `problem.fields` and
    `problem.guards` in Z3 `QF_LRA`, never derived from `cert.transitions`.
    All obligations are evaluated even if one fails so isolated mutations show
    which obligations pass and which fail.
    """
    problem = _validate_problem(problem)
    dim = problem.dim
    H = mat_to_fracs(cert.H)
    if not H:
        raise ValueError("PublicCertificate H must have at least one row")
    for idx, row in enumerate(H):
        if len(row) != dim:
            raise ValueError(f"H row {idx} has length {len(row)} != {dim}")
    norm_transitions = (
        tuple(mat_to_fracs(A_e) for A_e in cert.transitions) if cert.transitions is not None else None
    )
    norm_guard_weights = mat_to_fracs(cert.guard_weights) if cert.guard_weights is not None else None
    norm_caller_openings = mat_to_fracs(cert.caller_openings) if cert.caller_openings is not None else None

    obligations: dict[str, tuple[str, dict | None]] = {}
    xs = [z3.Real(f"x_{j}") for j in range(dim)]

    def poly_holds(vec_vars: Sequence[z3.ArithRef]) -> list[z3.BoolRef]:
        return [_z3_lin(row, vec_vars) >= 0 for row in H]

    def poly_violated(vec_vars: Sequence[z3.ArithRef]) -> z3.BoolRef:
        return z3.Or(*[_z3_lin(row, vec_vars) < 0 for row in H])

    # 1. Nonemptiness of the polyhedron at height 1 (affine) or nonzero/feasible (cone).
    if problem.mode == "affine":
        status, model = _solve_unsat([xs[-1] == 1, *poly_holds(xs)])
        if status == "sat":
            obligations["nonempty"] = ("pass", None)
        else:
            obligations["nonempty"] = ("fail", {"reason": "empty height-1 polyhedron"})
    else:
        status, model = _solve_unsat(poly_holds(xs))
        if status == "sat":
            obligations["nonempty"] = ("pass", None)
        else:
            obligations["nonempty"] = ("fail", {"reason": "empty cone"})

    # 2. Caller inclusion (convex combination of bases + conic combination of rays;
    #    plus direct H-rep check if caller_hrep is provided).
    lam = [z3.Real(f"lam_{j}") for j in range(len(problem.bases))]
    mu = [z3.Real(f"mu_{m}") for m in range(len(problem.rays))]
    caller_constraints: list[z3.BoolRef] = [v >= 0 for v in lam] + [v >= 0 for v in mu]
    if problem.mode == "affine":
        caller_constraints.append(z3.Sum(*lam) == 1 if len(lam) > 1 else lam[0] == 1)
    for coord in range(dim):
        terms = [_z3_rat(problem.bases[j][coord]) * lam[j] for j in range(len(problem.bases)) if problem.bases[j][coord] != 0]
        terms += [_z3_rat(problem.rays[m][coord]) * mu[m] for m in range(len(problem.rays)) if problem.rays[m][coord] != 0]
        rhs = z3.Sum(*terms) if len(terms) > 1 else (terms[0] if terms else z3.RealVal(0))
        caller_constraints.append(xs[coord] == rhs)
    status, model = _solve_unsat(caller_constraints + [poly_violated(xs)])
    if status == "unsat":
        if problem.caller_hrep is not None:
            h_constraints = ([xs[-1] == 1] if problem.mode == "affine" else []) + [
                _z3_lin(row, xs) >= 0 for row in problem.caller_hrep
            ]
            h_status, h_model = _solve_unsat(h_constraints + [poly_violated(xs)])
            if h_status == "unsat":
                obligations["caller_inclusion"] = ("pass", None)
            else:
                pt = [_model_frac(h_model, v) for v in xs]
                bad_rows = [i for i, row in enumerate(H) if frac_dot(row, tuple(pt)) < 0]
                obligations["caller_inclusion"] = (
                    "fail",
                    {"source": "caller_hrep", "point": fmt_vec(pt), "violated_rows": bad_rows},
                )
        else:
            obligations["caller_inclusion"] = ("pass", None)
    else:
        pt = [_model_frac(model, v) for v in xs]
        bad_rows = [i for i, row in enumerate(H) if frac_dot(row, tuple(pt)) < 0]
        obligations["caller_inclusion"] = (
            "fail",
            {
                "point": fmt_vec(pt),
                "base_weights": fmt_vec([_model_frac(model, v) for v in lam]),
                "ray_weights": fmt_vec([_model_frac(model, v) for v in mu]),
                "violated_rows": bad_rows,
                "slacks": [fmt_frac(frac_dot(H[i], tuple(pt))) for i in bad_rows],
            },
        )

    # 2b. If caller_hrep is supplied, verify exact H/V equivalence V(C) == H(C).
    if problem.caller_hrep is not None:
        obligations["caller_hv_consistent"] = _check_caller_hv_equivalence(problem)

    # 3. Explicit recession / lineality direction inclusion at height 0.
    if problem.rays:
        ray_constraints: list[z3.BoolRef] = [v >= 0 for v in mu]
        for coord in range(dim):
            terms = [_z3_rat(problem.rays[m][coord]) * mu[m] for m in range(len(problem.rays)) if problem.rays[m][coord] != 0]
            rhs = z3.Sum(*terms) if len(terms) > 1 else (terms[0] if terms else z3.RealVal(0))
            ray_constraints.append(xs[coord] == rhs)
        status, model = _solve_unsat(ray_constraints + [poly_violated(xs)])
        if status == "unsat":
            if problem.caller_hrep is not None and problem.mode == "affine":
                h_rec = [xs[-1] == 0] + [_z3_lin(row, xs) >= 0 for row in problem.caller_hrep]
                hr_status, hr_model = _solve_unsat(h_rec + [poly_violated(xs)])
                if hr_status == "unsat":
                    obligations["recession_inclusion"] = ("pass", None)
                else:
                    direction = [_model_frac(hr_model, v) for v in xs]
                    bad_rows = [i for i, row in enumerate(H) if frac_dot(row, tuple(direction)) < 0]
                    obligations["recession_inclusion"] = (
                        "fail",
                        {
                            "source": "caller_hrep",
                            "direction": fmt_vec(direction),
                            "violated_rows": bad_rows,
                        },
                    )
            else:
                obligations["recession_inclusion"] = ("pass", None)
        else:
            direction = [_model_frac(model, v) for v in xs]
            bad_rows = [i for i, row in enumerate(H) if frac_dot(row, tuple(direction)) < 0]
            obligations["recession_inclusion"] = (
                "fail",
                {
                    "direction": fmt_vec(direction),
                    "ray_weights": fmt_vec([_model_frac(model, v) for v in mu]),
                    "violated_rows": bad_rows,
                    "slacks": [fmt_frac(frac_dot(H[i], tuple(direction))) for i in bad_rows],
                },
            )

    # 4. Field closure for each field F_e directly (height 1 and height 0 in affine mode).
    for e, field in enumerate(problem.fields):
        child = [_z3_lin(field[row_idx], xs) for row_idx in range(dim)]
        slices = [("height1", [xs[-1] == 1]), ("height0", [xs[-1] == 0])] if problem.mode == "affine" else [("cone", [])]
        fail_info = None
        for slice_name, extra in slices:
            status, model = _solve_unsat(extra + poly_holds(xs) + [poly_violated(child)])
            if status == "sat":
                pt = tuple(_model_frac(model, v) for v in xs)
                img = frac_mat_vec(field, pt)
                bad_rows = [i for i, row in enumerate(H) if frac_dot(row, img) < 0]
                fail_info = {
                    "slice": slice_name,
                    "point": fmt_vec(pt),
                    "child": fmt_vec(img),
                    "violated_rows": bad_rows,
                    "child_slacks": [fmt_frac(frac_dot(H[i], img)) for i in bad_rows],
                }
                break
        obligations[f"field_closure[{e}]"] = ("pass", None) if fail_info is None else ("fail", fail_info)

    # 5. Guard inclusion for every guard b_i (height 1 and height 0 in affine mode).
    for i, guard in enumerate(problem.guards):
        slices = [("height1", [xs[-1] == 1]), ("height0", [xs[-1] == 0])] if problem.mode == "affine" else [("cone", [])]
        fail_info = None
        for slice_name, extra in slices:
            status, model = _solve_unsat(extra + poly_holds(xs) + [_z3_lin(guard, xs) < 0])
            if status == "sat":
                pt = tuple(_model_frac(model, v) for v in xs)
                fail_info = {
                    "slice": slice_name,
                    "point": fmt_vec(pt),
                    "guard_slack": fmt_frac(frac_dot(guard, pt)),
                }
                break
        obligations[f"guard[{i}]"] = ("pass", None) if fail_info is None else ("fail", fail_info)

    # 6. Pure-Fraction shared-slack witness identities (when provided).
    if norm_transitions is not None or norm_guard_weights is not None or norm_caller_openings is not None:
        errors: list[str] = []
        m = len(H)
        if norm_transitions is None or len(norm_transitions) != len(problem.fields):
            errors.append("transitions count mismatch")
        else:
            for e, (field, A_e) in enumerate(zip(problem.fields, norm_transitions)):
                if len(A_e) != m or any(len(row) != m for row in A_e):
                    errors.append(f"A[{e}] shape mismatch")
                else:
                    if not frac_is_nonneg_mat(A_e):
                        errors.append(f"A[{e}] has negative entry")
                    if frac_mat_mul(H, field) != frac_mat_mul(A_e, H):
                        errors.append(f"H * F[{e}] != A[{e}] * H")
        if norm_guard_weights is None:
            errors.append("missing guard_weights")
        else:
            D = norm_guard_weights
            if len(D) != len(problem.guards) or any(len(row) != m for row in D):
                errors.append("D shape mismatch")
            else:
                if not frac_is_nonneg_mat(D):
                    errors.append("D has negative entry")
                if problem.guards != frac_mat_mul(D, H):
                    errors.append("B != D * H")
        if norm_caller_openings is None:
            errors.append("missing caller_openings")
        else:
            U = norm_caller_openings
            V = cols_to_mat(problem.generators, dim)
            if len(U) != m or any(len(row) != len(problem.generators) for row in U):
                errors.append("U shape mismatch")
            else:
                if not frac_is_nonneg_mat(U):
                    errors.append("U has negative entry")
                if U != frac_mat_mul(H, V):
                    errors.append("U != H * V")
        obligations["witness_identities"] = ("pass", None) if not errors else ("fail", {"errors": errors})

    ok = all(status == "pass" for status, _ in obligations.values())
    return CheckResult(ok=ok, obligations=obligations)


def check_lifted_certificate(problem: Problem, lifted: LiftedCertificate) -> CheckResult:
    """Independently verify a Review 65 lifted cone certificate in exact Fraction + Z3 QF_LRA."""
    problem = _validate_problem(problem)
    dim = problem.dim
    if lifted.n_public != dim:
        raise ValueError(f"Lifted n_public {lifted.n_public} != problem dim {dim}")
    total_vars = lifted.n_public + lifted.n_aux
    norm_eqs = tuple(vec_to_fracs(row) for row in lifted.equalities)
    for idx, row in enumerate(norm_eqs):
        if len(row) != total_vars:
            raise ValueError(f"Equality row {idx} has length {len(row)} != {total_vars}")
    for k in lifted.nonneg_indices:
        if isinstance(k, bool) or not isinstance(k, int) or not (0 <= k < lifted.n_aux):
            raise ValueError(f"nonneg index {k!r} out of range 0..{lifted.n_aux - 1}")
    if len(lifted.caller_witnesses) != len(problem.generators):
        raise ValueError(
            f"Expected {len(problem.generators)} caller witnesses, got {len(lifted.caller_witnesses)}"
        )
    norm_witnesses = tuple(vec_to_fracs(w) for w in lifted.caller_witnesses)
    for idx, w in enumerate(norm_witnesses):
        if len(w) != lifted.n_aux:
            raise ValueError(f"Caller witness {idx} has length {len(w)} != {lifted.n_aux}")
    if len(lifted.field_witness_maps) != len(problem.fields):
        raise ValueError(
            f"Expected {len(problem.fields)} field witness maps, got {len(lifted.field_witness_maps)}"
        )
    norm_field_maps = tuple(mat_to_fracs(M_e) for M_e in lifted.field_witness_maps)
    for e, M_e in enumerate(norm_field_maps):
        if len(M_e) != lifted.n_aux or any(len(row) != lifted.n_aux for row in M_e):
            raise ValueError(f"Field witness map {e} is not {lifted.n_aux}x{lifted.n_aux}")
    lifted = LiftedCertificate(
        equalities=norm_eqs,
        n_public=lifted.n_public,
        n_aux=lifted.n_aux,
        nonneg_indices=tuple(lifted.nonneg_indices),
        caller_witnesses=norm_witnesses,
        field_witness_maps=norm_field_maps,
    )

    obligations: dict[str, tuple[str, dict | None]] = {}
    xs = [z3.Real(f"x_{j}") for j in range(dim)]
    ws = [z3.Real(f"w_{k}") for k in range(lifted.n_aux)]

    def lifted_holds(x_vars: Sequence[z3.ArithRef], w_vars: Sequence[z3.ArithRef]) -> list[z3.BoolRef]:
        combined = list(x_vars) + list(w_vars)
        eqs = [_z3_lin(row, combined) == 0 for row in lifted.equalities]
        nn = [w_vars[k] >= 0 for k in lifted.nonneg_indices]
        return eqs + nn

    def lifted_violated(x_vars: Sequence[z3.ArithRef], w_vars: Sequence[z3.ArithRef]) -> z3.BoolRef:
        combined = list(x_vars) + list(w_vars)
        clauses = [_z3_lin(row, combined) != 0 for row in lifted.equalities]
        clauses += [w_vars[k] < 0 for k in lifted.nonneg_indices]
        return z3.Or(*clauses) if clauses else z3.BoolVal(False)

    # 1. Caller base witnesses (exact Fraction check + convex combination check).
    base_failures: list[dict] = []
    for j, base in enumerate(problem.bases):
        w = lifted.caller_witnesses[j]
        if len(w) != lifted.n_aux:
            raise ValueError(f"Caller witness {j} has length {len(w)} != {lifted.n_aux}")
        comb_vec = base + w
        bad_eqs = [r for r, row in enumerate(lifted.equalities) if frac_dot(row, comb_vec) != 0]
        bad_nn = [k for k in lifted.nonneg_indices if w[k] < 0]
        if bad_eqs or bad_nn:
            base_failures.append(
                {
                    "generator_index": j,
                    "generator": fmt_vec(base),
                    "violated_equalities": bad_eqs,
                    "negative_witness_coords": {k: fmt_frac(w[k]) for k in bad_nn},
                }
            )
    obligations["caller_inclusion"] = (
        ("pass", None) if not base_failures else ("fail", {"failures": base_failures})
    )

    # 1b. If caller_hrep is supplied, verify exact equivalence H(C) == V(C) so generator
    #     inclusion plus convexity of L covers every point and direction in caller_hrep.
    if problem.caller_hrep is not None:
        obligations["caller_hv_consistent"] = _check_caller_hv_equivalence(problem)

    # 2. Caller ray / lineality witnesses at height 0.
    if problem.rays:
        ray_failures: list[dict] = []
        offset = len(problem.bases)
        for m, ray in enumerate(problem.rays):
            w = lifted.caller_witnesses[offset + m]
            if len(w) != lifted.n_aux:
                raise ValueError(f"Ray witness {m} has length {len(w)} != {lifted.n_aux}")
            comb_vec = ray + w
            bad_eqs = [r for r, row in enumerate(lifted.equalities) if frac_dot(row, comb_vec) != 0]
            bad_nn = [k for k in lifted.nonneg_indices if w[k] < 0]
            if bad_eqs or bad_nn:
                ray_failures.append(
                    {
                        "ray_index": m,
                        "direction": fmt_vec(ray),
                        "violated_equalities": bad_eqs,
                        "negative_witness_coords": {k: fmt_frac(w[k]) for k in bad_nn},
                    }
                )
        obligations["recession_inclusion"] = (
            ("pass", None) if not ray_failures else ("fail", {"failures": ray_failures})
        )

    # 3. Closure under each field F_e with explicit witness update w' = M_e w.
    for e, (field, M_e) in enumerate(zip(problem.fields, lifted.field_witness_maps)):
        x_next = [_z3_lin(field[r], xs) for r in range(dim)]
        w_next = [_z3_lin(M_e[r], ws) for r in range(lifted.n_aux)]
        slices = [("height1", [xs[-1] == 1]), ("height0", [xs[-1] == 0])] if problem.mode == "affine" else [("cone", [])]
        fail_info = None
        for slice_name, extra in slices:
            status, model = _solve_unsat(extra + lifted_holds(xs, ws) + [lifted_violated(x_next, w_next)])
            if status == "sat":
                pt = tuple(_model_frac(model, v) for v in xs)
                wit = tuple(_model_frac(model, v) for v in ws)
                pt_next = frac_mat_vec(field, pt)
                wit_next = frac_mat_vec(M_e, wit)
                comb_next = pt_next + wit_next
                bad_eqs = [r for r, row in enumerate(lifted.equalities) if frac_dot(row, comb_next) != 0]
                bad_nn = [k for k in lifted.nonneg_indices if wit_next[k] < 0]
                fail_info = {
                    "slice": slice_name,
                    "point": fmt_vec(pt),
                    "parent_witness": fmt_vec(wit),
                    "nonzero_parent_witness_coords": {k: fmt_frac(wit[k]) for k in range(len(wit)) if wit[k] != 0},
                    "child": fmt_vec(pt_next),
                    "child_witness": fmt_vec(wit_next),
                    "violated_equalities": bad_eqs[:5],
                    "negative_child_witness_coords": {k: fmt_frac(wit_next[k]) for k in bad_nn[:5]},
                }
                break
        obligations[f"field_closure[{e}]"] = ("pass", None) if fail_info is None else ("fail", fail_info)

    # 4. Every guard b_i on the lifted cone.
    for i, guard in enumerate(problem.guards):
        slices = [("height1", [xs[-1] == 1]), ("height0", [xs[-1] == 0])] if problem.mode == "affine" else [("cone", [])]
        fail_info = None
        for slice_name, extra in slices:
            status, model = _solve_unsat(extra + lifted_holds(xs, ws) + [_z3_lin(guard, xs) < 0])
            if status == "sat":
                pt = tuple(_model_frac(model, v) for v in xs)
                wit = tuple(_model_frac(model, v) for v in ws)
                fail_info = {
                    "slice": slice_name,
                    "point": fmt_vec(pt),
                    "parent_witness": fmt_vec(wit),
                    "guard_slack": fmt_frac(frac_dot(guard, pt)),
                }
                break
        obligations[f"guard[{i}]"] = ("pass", None) if fail_info is None else ("fail", fail_info)

    # 5. Nonemptiness of the lifted cone at height 1 (affine) or cone.
    extra_ne = [xs[-1] == 1] if problem.mode == "affine" else []
    status, _ = _solve_unsat(extra_ne + lifted_holds(xs, ws))
    obligations["nonempty"] = ("pass", None) if status == "sat" else ("fail", {"reason": "empty lifted cone"})

    ok = all(status == "pass" for status, _ in obligations.values())
    return CheckResult(ok=ok, obligations=obligations)


def check_projection_inclusion(
    problem: Problem,
    lifted: LiftedCertificate,
    public: PublicCertificate,
) -> tuple[bool, dict | None]:
    """Verify in QF_LRA that every public point admitted by `lifted` satisfies `public.H`."""
    dim = problem.dim
    xs = [z3.Real(f"x_{j}") for j in range(dim)]
    ws = [z3.Real(f"w_{k}") for k in range(lifted.n_aux)]
    combined = xs + ws
    constraints = [_z3_lin(row, combined) == 0 for row in lifted.equalities]
    constraints += [ws[k] >= 0 for k in lifted.nonneg_indices]
    if problem.mode == "affine":
        constraints.append(xs[-1] == 1)
    constraints.append(z3.Or(*[_z3_lin(row, xs) < 0 for row in public.H]))
    status, model = _solve_unsat(constraints)
    if status == "unsat":
        return True, None
    pt = tuple(_model_frac(model, v) for v in xs)
    return False, {"point": fmt_vec(pt)}


# ---------------------------------------------------------------------------
# Historical module loader and dynamic case recorder
# ---------------------------------------------------------------------------


def load_historical_module():
    spec = importlib.util.spec_from_file_location("thesis_review_65_hist", HISTORICAL_SCRIPT)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Could not load {HISTORICAL_SCRIPT}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


@dataclass(frozen=True)
class HistoricalCase:
    index: int
    name: str
    mode: str  # "affine" or "cone"
    field: sp.Matrix
    guards: tuple[sp.Matrix, ...]
    generators: tuple[sp.Matrix, ...]
    scalar_verdict: bool
    note: str


HISTORICAL_METADATA: tuple[tuple[str, str, str], ...] = (
    ("increasing_margin", "affine", "safe caller with n+2-cos(n theta) >= n+1; peripheral roots of infinite order"),
    ("halved_rotation", "affine", "strict spectral gap (rot/2 + drift)"),
    ("caller_cancellation", "affine", "rotation unreachable from (0,0,2,1)"),
    ("guard_cancellation", "affine", "rotation unobserved by guard t >= 0"),
    ("unhalved_ray_failure", "affine", "base (0,0,2,1) plus ray (1,0,1,0) with safe slack 1-cos(n theta) >= 0 and nonperiodic peripheral roots"),
    ("negative_ray_guard_failure", "affine", "ray (-1,0,0,0) violates x >= 0 at n=0"),
    ("flip_positive", "cone", "diag(2,-2,1/2): odd residue cancels both +-2 poles"),
    ("flip_negative", "cone", "diag(2,-2,1/2) at (1,1,-1): odd residue is negative at n=1"),
    ("masked_buried_poles", "cone", "diag(2,-2,1,rot): odd residue exposes 1 and e^{+-i theta}"),
    ("third_periodic", "cone", "diag(1,third): period-3 positive sequence 3,2,1,..."),
    ("shift_positive", "cone", "3x3 nilpotent shift with finite support 1,0,2,0,..."),
    ("shift_negative", "cone", "3x3 nilpotent shift violating guard at n=2 (s_2=-2)"),
    ("square_99_minus_1", "cone", "(n-99)^2 - 1 violates guard at n=99"),
    ("square_99", "cone", "(n-99)^2 touches 0 at n=99; triple root 1"),
    ("fibonacci", "cone", "Fibonacci matrix [[0,1],[1,1]] with irrational dominant root phi"),
    ("complex_repeated_transient", "cone", "diag(drift, kron(drift, rot/2)): repeated complex poles + repeated dominant 1"),
)


def record_historical_cases(hist) -> list[HistoricalCase]:
    """Run `thesis-review-65.py:examples()` while recording every call to `covers`."""
    if not __debug__:
        raise RuntimeError(
            "Assertions are disabled (python -O); cannot record historical calls inside examples()"
        )
    recorded: list[tuple[sp.Matrix, tuple[sp.Matrix, ...], tuple[sp.Matrix, ...], bool]] = []
    original_covers = hist.covers

    def wrapped_covers(field, guards, generators):
        verdict = original_covers(field, guards, generators)
        recorded.append((field.copy(), tuple(g.copy() for g in guards), tuple(v.copy() for v in generators), bool(verdict)))
        return verdict

    hist.covers = wrapped_covers
    try:
        # Suppress historical print line during recording by redirecting stdout temporarily.
        import io
        from contextlib import redirect_stdout

        buf = io.StringIO()
        with redirect_stdout(buf):
            hist.examples()
    finally:
        hist.covers = original_covers

    if len(recorded) != len(HISTORICAL_METADATA):
        raise RuntimeError(
            f"Expected {len(HISTORICAL_METADATA)} historical calls from examples(), got {len(recorded)}"
        )

    cases: list[HistoricalCase] = []
    for idx, ((field, guards, generators, verdict), (name, mode, note)) in enumerate(
        zip(recorded, HISTORICAL_METADATA)
    ):
        cases.append(
            HistoricalCase(
                index=idx,
                name=name,
                mode=mode,
                field=field,
                guards=guards,
                generators=generators,
                scalar_verdict=verdict,
                note=note,
            )
        )
    return cases


# ---------------------------------------------------------------------------
# General Tier 0-3 scalar nonnegative realization synthesizer
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ScalarRealization:
    """Exact nonnegative rational realization s_n = a A^n u."""

    a: tuple[Fraction, ...]
    A: tuple[tuple[Fraction, ...], ...]
    u: tuple[Fraction, ...]
    tier: str

    @property
    def dim(self) -> int:
        return len(self.u)


@dataclass(frozen=True)
class UncertifiedPositive:
    """Explicit report when the scalar test says True outside the constructor's scope."""

    reason: str


def _zero_mat(rows: int, cols: int) -> list[list[Fraction]]:
    return [[Fraction(0) for _ in range(cols)] for _ in range(rows)]


def _direct_sum_realizations(parts: Sequence[ScalarRealization], tier: str) -> ScalarRealization:
    nonempty = [p for p in parts if p.dim > 0]
    total = sum(p.dim for p in nonempty)
    if total == 0:
        return ScalarRealization(a=(), A=(), u=(), tier=tier)
    A = _zero_mat(total, total)
    a: list[Fraction] = []
    u: list[Fraction] = []
    offset = 0
    for part in nonempty:
        d = part.dim
        for i in range(d):
            for j in range(d):
                A[offset + i][offset + j] = part.A[i][j]
        a.extend(part.a)
        u.extend(part.u)
        offset += d
    return ScalarRealization(
        a=tuple(a),
        A=tuple(tuple(row) for row in A),
        u=tuple(u),
        tier=tier,
    )


def _interleave_residues(residues: Sequence[ScalarRealization], tier: str) -> ScalarRealization:
    """Combine realizations of s_{p k + r} (r=0..p-1) into one realization of s_n."""
    p = len(residues)
    if p == 1:
        r0 = residues[0]
        return ScalarRealization(a=r0.a, A=r0.A, u=r0.u, tier=tier)
    blocks: list[ScalarRealization] = []
    for r, res in enumerate(residues):
        m = res.dim
        if m == 0:
            continue
        dim = p * m
        A = _zero_mat(dim, dim)
        # Block t -> block t+1 by identity for 0 <= t < p-1.
        for t in range(p - 1):
            for i in range(m):
                A[(t + 1) * m + i][t * m + i] = Fraction(1)
        # Block p-1 -> block 0 by res.A.
        for i in range(m):
            for j in range(m):
                A[i][(p - 1) * m + j] = res.A[i][j]
        u = [Fraction(0)] * dim
        for i in range(m):
            u[i] = res.u[i]
        a = [Fraction(0)] * dim
        for i in range(m):
            a[r * m + i] = res.a[i]
        blocks.append(
            ScalarRealization(
                a=tuple(a),
                A=tuple(tuple(row) for row in A),
                u=tuple(u),
                tier=tier,
            )
        )
    return _direct_sum_realizations(blocks, tier=tier)


def _prepend_delay(prefix: Sequence[Fraction], tail: ScalarRealization, tier: str) -> ScalarRealization:
    """Realize prefix[0..N-1] followed by tail[0, 1, ...] with an N-state shift chain."""
    N = len(prefix)
    if N == 0:
        return ScalarRealization(a=tail.a, A=tail.A, u=tail.u, tier=tier)
    if any(x < 0 for x in prefix):
        raise ValueError("Cannot prepend delay with negative prefix entry")
    m = tail.dim
    dim = N + m
    A = _zero_mat(dim, dim)
    for k in range(N - 1):
        A[k + 1][k] = Fraction(1)
    for i in range(m):
        A[N + i][N - 1] = tail.u[i]
    for i in range(m):
        for j in range(m):
            A[N + i][N + j] = tail.A[i][j]
    u = tuple(Fraction(1 if k == 0 else 0) for k in range(dim))
    a = tuple(prefix) + tail.a
    return ScalarRealization(
        a=a,
        A=tuple(tuple(row) for row in A),
        u=u,
        tier=tier,
    )


def _pascal_jordan(h: int) -> tuple[tuple[Fraction, ...], ...]:
    """Upper-triangular h x h matrix J_h with 1s on diagonal and superdiagonal.

    Acting on e_{h-1} = (0,...,0,1)^T produces (C(m,h-1), ..., C(m,1), C(m,0))^T.
    """
    J = _zero_mat(h, h)
    for i in range(h):
        J[i][i] = Fraction(1)
        if i + 1 < h:
            J[i][i + 1] = Fraction(1)
    return tuple(tuple(row) for row in J)


def _eval_binomial_poly(coeffs: Sequence[Fraction], n: int) -> Fraction:
    return sum((coeffs[j] * comb(n, j) for j in range(len(coeffs))), Fraction(0))


def _binomial_coeffs_subsequence(coeffs: Sequence[Fraction], start: int, step: int) -> list[Fraction]:
    """Exact binomial coefficients d_0..d_{h-1} of m -> P(start + step * m)."""
    h = len(coeffs)
    vals = [_eval_binomial_poly(coeffs, start + step * m) for m in range(h)]
    diffs: list[Fraction] = []
    while vals:
        diffs.append(vals[0])
        vals = [b - a for a, b in zip(vals, vals[1:])]
    return diffs


def _mat_inf_norm(M: tuple[tuple[Fraction, ...], ...]) -> Fraction:
    return max((sum((abs(x) for x in row), Fraction(0)) for row in M), default=Fraction(0))


def _companion_matrix(q: Sequence[Fraction]) -> tuple[tuple[Fraction, ...], ...]:
    """Companion matrix of monic ascending polynomial q (len(q) = d + 1, q[-1] = 1)."""
    d = len(q) - 1
    T = _zero_mat(d, d)
    for i in range(d - 1):
        T[i][i + 1] = Fraction(1)
    for j in range(d):
        T[d - 1][j] = -q[j]
    return tuple(tuple(row) for row in T)


def _realize_tier2_rational_dominant(
    initial: Sequence[Fraction],
    rho: Fraction,
    order: int,
    q: Sequence[Fraction],
) -> ScalarRealization | None:
    """Construct exact nonnegative rational realization for unique rational dominant root rho > 0."""
    d_e = len(q) - 1
    # Exact binomial decomposition y_n = t_n / rho^n = P(n) + e_n (all Fraction).
    seq = [initial[i] / (rho**i) for i in range(len(initial))]
    values = [sum((q[j] * seq[i + j] for j in range(len(q))), Fraction(0)) for i in range(order)]
    differences: list[Fraction] = []
    while values:
        differences.append(values[0])
        values = [b - a for a, b in zip(values, values[1:])]
    shifted = [
        sum((comb(i, j) * q[i] for i in range(j, len(q))), Fraction(0))
        for j in range(order)
    ]
    poly_coeffs = [Fraction(0)] * order
    for i in reversed(range(order)):
        rhs = differences[i] - sum(
            (shifted[j - i] * poly_coeffs[j] for j in range(i + 1, order)), Fraction(0)
        )
        poly_coeffs[i] = rhs / shifted[0]
    if poly_coeffs[-1] < 0:
        return None

    # Extend normalized error sequence e_n on demand.
    e_seq = [
        seq[i] - _eval_binomial_poly(poly_coeffs, i)
        for i in range(d_e)
    ]

    def ensure_error(up_to: int) -> None:
        while len(e_seq) <= up_to:
            nxt = -sum((q[j] * e_seq[len(e_seq) - d_e + j] for j in range(d_e)), Fraction(0))
            e_seq.append(nxt)

    def term_at(n: int) -> Fraction:
        y_n = _eval_binomial_poly(poly_coeffs, n)
        if d_e > 0:
            ensure_error(n)
            y_n += e_seq[n]
        return y_n * (rho**n)

    # Pure polynomial tail (no transient): d_e == 0.
    if d_e == 0:
        N = 0
        prefix: list[Fraction] = []
        while True:
            t_N = term_at(N)
            if t_N < 0:
                return None
            d_coeffs = _binomial_coeffs_subsequence(poly_coeffs, N, 1)
            if min(d_coeffs) >= 0:
                break
            prefix.append(t_N)
            N += 1
        J = _pascal_jordan(order)
        A_tail = tuple(tuple(rho * x for x in row) for row in J)
        u_tail = tuple(rho**N if i == order - 1 else Fraction(0) for i in range(order))
        a_tail = tuple(reversed(d_coeffs))
        tail = ScalarRealization(a=a_tail, A=A_tail, u=u_tail, tier="tier2-rational-poly")
        return _prepend_delay(prefix, tail, tier="tier2-rational-poly")

    # Nontrivial Schur-stable transient: find smallest M >= 1 with ||T^M||_inf <= 1.
    T = _companion_matrix(q)
    TM = T
    M = 1
    while _mat_inf_norm(TM) > 1:
        TM = frac_mat_mul(TM, T)
        M += 1

    T_pos = tuple(tuple(x if x > 0 else Fraction(0) for x in row) for row in TM)
    T_neg = tuple(tuple(-x if x < 0 else Fraction(0) for x in row) for row in TM)
    r_slack = tuple(
        Fraction(1) - sum((T_pos[i][j] + T_neg[i][j] for j in range(d_e)), Fraction(0))
        for i in range(d_e)
    )
    assert all(x >= 0 for x in r_slack)

    # Advance prefix N until every sub-residue q_0 in 0..M-1 has nonnegative Q_{q_0}(m) = P(N+q_0+Mm) - eps_{q_0}.
    N = 0
    prefix = []
    while True:
        t_N = term_at(N)
        if t_N < 0:
            return None
        # Also verify the next M terms are nonnegative before certifying N.
        ensure_error(N + M + d_e)
        if any(term_at(N + q0) < 0 for q0 in range(M)):
            return None
        sub_data: list[tuple[list[Fraction], Fraction, list[Fraction]]] = []
        ready = True
        for q0 in range(M):
            win = [e_seq[N + q0 + k] for k in range(d_e)]
            eps = max((abs(x) for x in win), default=Fraction(0))
            d_coeffs = _binomial_coeffs_subsequence(poly_coeffs, N + q0, M)
            if d_coeffs[0] < eps or any(c < 0 for c in d_coeffs[1:]):
                ready = False
                break
            sub_data.append((d_coeffs, eps, win))
        if ready:
            break
        prefix.append(t_N)
        N += 1

    J = _pascal_jordan(order)
    rho_M = rho**M
    sub_realizations: list[ScalarRealization] = []
    for q0, (d_coeffs, eps, win) in enumerate(sub_data):
        scale_u = rho ** (N + q0)
        if eps == 0:
            A_sub = tuple(tuple(rho_M * x for x in row) for row in J)
            u_sub = tuple(scale_u if i == order - 1 else Fraction(0) for i in range(order))
            a_sub = tuple(reversed(d_coeffs))
            sub_realizations.append(
                ScalarRealization(a=a_sub, A=A_sub, u=u_sub, tier="tier2-signed-doubling")
            )
            continue
        dim = order + 2 * d_e
        B = _zero_mat(dim, dim)
        for i in range(order):
            for j in range(order):
                B[i][j] = J[i][j]
        for i in range(d_e):
            B[order + i][order - 1] = r_slack[i]
            B[order + d_e + i][order - 1] = r_slack[i]
            for j in range(d_e):
                B[order + i][order + j] = T_pos[i][j]
                B[order + i][order + d_e + j] = T_neg[i][j]
                B[order + d_e + i][order + j] = T_neg[i][j]
                B[order + d_e + i][order + d_e + j] = T_pos[i][j]
        A_sub = tuple(tuple(rho_M * x for x in row) for row in B)
        z0 = [x / eps for x in win]
        u_vec = (
            [Fraction(0)] * (order - 1)
            + [Fraction(1)]
            + [Fraction(1) + x for x in z0]
            + [Fraction(1) - x for x in z0]
        )
        u_sub = tuple(scale_u * x for x in u_vec)
        a_poly = list(reversed(d_coeffs))
        a_poly[-1] -= eps
        a_vec = a_poly + [eps] + [Fraction(0)] * (2 * d_e - 1)
        sub_realizations.append(
            ScalarRealization(a=tuple(a_vec), A=A_sub, u=u_sub, tier="tier2-signed-doubling")
        )

    tail = _interleave_residues(sub_realizations, tier="tier2-signed-doubling")
    return _prepend_delay(prefix, tail, tier="tier2-signed-doubling")


def _synchronized_span_basis(
    fields: Sequence[tuple[tuple[Fraction, ...], ...]],
    v: tuple[Fraction, ...],
    real_As: Sequence[tuple[tuple[Fraction, ...], ...]],
    u: tuple[Fraction, ...],
) -> list[tuple[Fraction, ...]]:
    """Exact rational basis of S = span{(F_w v, A_w u) : w in words}."""
    basis: list[tuple[Fraction, ...]] = []
    pivots: list[tuple[int, list[Fraction]]] = []
    queue: deque[tuple[tuple[Fraction, ...], tuple[Fraction, ...]]] = deque()

    def try_add(x_vec: tuple[Fraction, ...], h_vec: tuple[Fraction, ...]) -> bool:
        vec = x_vec + h_vec
        rem = list(vec)
        for col, prow in pivots:
            factor = rem[col]
            if factor != 0:
                for k in range(col, len(rem)):
                    rem[k] -= factor * prow[k]
        first = next((k for k, val in enumerate(rem) if val != 0), None)
        if first is None:
            return False
        inv = Fraction(1) / rem[first]
        pivots.append((first, [val * inv for val in rem]))
        basis.append(vec)
        queue.append((x_vec, h_vec))
        return True

    try_add(v, u)
    while queue:
        x_cur, h_cur = queue.popleft()
        for F_e, A_e in zip(fields, real_As):
            try_add(frac_mat_vec(F_e, x_cur), frac_mat_vec(A_e, h_cur))
    return basis


def _verify_scalar_realization_exact(
    F: tuple[tuple[Fraction, ...], ...],
    b: tuple[Fraction, ...],
    v: tuple[Fraction, ...],
    real: ScalarRealization,
) -> None:
    """Algebraically certify a A^n u == b F^n v for ALL n >= 0 via synchronized Krylov span."""
    assert frac_is_nonneg_vec(real.a), "Realization output row a has negative entry"
    assert frac_is_nonneg_mat(real.A), "Realization matrix A has negative entry"
    assert frac_is_nonneg_vec(real.u), "Realization initial vector u has negative entry"

    dim_x = len(v)
    basis_cols = _synchronized_span_basis((F,), v, (real.A,), real.u)

    # Check b x == a h on every basis vector of S = span{(F^n v, A^n u)}.
    for vec in basis_cols:
        lhs = frac_dot(b, vec[:dim_x])
        rhs = frac_dot(real.a, vec[dim_x:])
        if lhs != rhs:
            raise AssertionError(f"Synchronized Krylov equality failed: b x = {lhs} != a h = {rhs}")


def synthesize_scalar_realization(
    hist,
    field_sp: sp.Matrix,
    guard_sp: sp.Matrix,
    gen_sp: sp.Matrix,
) -> ScalarRealization | UncertifiedPositive | None:
    """Synthesize an exact nonnegative rational realization of s_n = b F^n v.

    Returns:
      - ScalarRealization if synthesized and algebraically verified on the Krylov span;
      - UncertifiedPositive if `hist.realisable` is True outside Tiers 0-3;
      - None if the sequence is not realizable (`hist.realisable` is False).
    """
    F_frac = mat_to_fracs(field_sp)
    b_frac = vec_to_fracs(guard_sp)
    v_frac = vec_to_fracs(gen_sp)

    def _realize_direct(
        poly: sp.Poly,
        initial_sp: Sequence,
        F_loc: tuple[tuple[Fraction, ...], ...],
        b_loc: tuple[Fraction, ...],
        v_loc: tuple[Fraction, ...],
    ) -> ScalarRealization | UncertifiedPositive | str | None:
        initial = [to_fraction(x) for x in initial_sp]
        if any(x < 0 for x in initial):
            return None
        deg = poly.degree()
        if deg == 0 or all(x == 0 for x in initial):
            return ScalarRealization(a=(), A=(), u=(), tier="tier0-zero")
        # Tier 1: finite support (X^deg).
        if poly == sp.Poly(hist.X**deg, hist.X):
            A = _zero_mat(deg, deg)
            for i in range(deg - 1):
                A[i + 1][i] = Fraction(1)
            u = tuple(Fraction(1 if i == 0 else 0) for i in range(deg))
            return ScalarRealization(
                a=tuple(initial),
                A=tuple(tuple(row) for row in A),
                u=u,
                tier="tier1-finite-support",
            )
        # Tier 3a: nonnegative companion recurrence (works for rational and irrational roots).
        # poly(X) = X^deg - sum_{j=0}^{deg-1} c_j X^j.
        all_coeffs = [to_fraction(c) for c in poly.all_coeffs()]  # descending
        rec_coeffs = [-c for c in reversed(all_coeffs[1:])]  # ascending c_0..c_{deg-1}
        if all(c >= 0 for c in rec_coeffs):
            A = _zero_mat(deg, deg)
            for i in range(deg - 1):
                A[i][i + 1] = Fraction(1)
            for j in range(deg):
                A[deg - 1][j] = rec_coeffs[j]
            a = tuple(Fraction(1 if i == 0 else 0) for i in range(deg))
            return ScalarRealization(
                a=a,
                A=tuple(tuple(row) for row in A),
                u=tuple(initial),
                tier="tier3-nonneg-companion",
            )
        # Tier 2: unique rational positive dominant root via dominant_part.
        part = hist.dominant_part(poly)
        if part is None:
            return "SPLIT"
        rho, mult, q_raw, _ = part
        if isinstance(rho, Fraction):
            q_frac = [to_fraction(c) for c in q_raw]
            return _realize_tier2_rational_dominant(initial, rho, mult, q_frac)
        # Irrational dominant root with negative recurrence coefficient:
        # Tier 3b fallback if the supplied (b, F, v) is already entrywise nonnegative.
        if frac_is_nonneg_mat(F_loc) and frac_is_nonneg_vec(b_loc) and frac_is_nonneg_vec(v_loc):
            return ScalarRealization(a=b_loc, A=F_loc, u=v_loc, tier="tier3-nonneg-input")
        # Otherwise check whether the scalar tail test accepts it.
        if hist.nonnegative_tail(initial_sp, part):
            return UncertifiedPositive(
                reason=(
                    f"irrational dominant root (minimal polynomial {poly.as_expr()}) "
                    "with negative companion recurrence coefficient"
                )
            )
        return None

    poly, initial_sp = hist.recurrence(field_sp, guard_sp, gen_sp)
    res = _realize_direct(poly, initial_sp, F_frac, b_frac, v_frac)
    if res == "SPLIT" or isinstance(res, UncertifiedPositive):
        step = hist.period(poly)
        if res == "SPLIT" or step > 1:
            jump = field_sp**step
            jump_frac = mat_to_fracs(jump)
            cur_gen = gen_sp
            residue_reals: list[ScalarRealization] = []
            tiers_seen: list[str] = []
            first_uncertified: UncertifiedPositive | None = None
            for _ in range(step):
                r_poly, r_init = hist.recurrence(jump, guard_sp, cur_gen)
                r_res = _realize_direct(r_poly, r_init, jump_frac, b_frac, vec_to_fracs(cur_gen))
                if r_res is None or r_res == "SPLIT":
                    return None
                if isinstance(r_res, UncertifiedPositive):
                    if first_uncertified is None:
                        first_uncertified = r_res
                else:
                    residue_reals.append(r_res)
                    tiers_seen.append(r_res.tier)
                cur_gen = field_sp * cur_gen
            if first_uncertified is not None:
                return res if isinstance(res, UncertifiedPositive) else first_uncertified
            tier_label = f"split(p={step}):" + "+".join(sorted(set(tiers_seen)))
            real = _interleave_residues(residue_reals, tier=tier_label)
            _verify_scalar_realization_exact(F_frac, b_frac, v_frac, real)
            return real
        return res

    if res is None:
        return None
    _verify_scalar_realization_exact(F_frac, b_frac, v_frac, res)
    return res


# ---------------------------------------------------------------------------
# Review 65 synchronized-span lifted-system builder
# ---------------------------------------------------------------------------


def _exact_left_nullspace(columns: Sequence[tuple[Fraction, ...]], ambient_dim: int) -> tuple[tuple[Fraction, ...], ...]:
    """Compute exact rational basis rows for the left nullspace of span(columns) in Q^ambient_dim."""
    if not columns:
        # Subspace is {0}: identity rows enforce all coordinates == 0.
        return tuple(
            tuple(Fraction(1 if j == i else 0) for j in range(ambient_dim))
            for i in range(ambient_dim)
        )
    # Build matrix M whose rows are the spanning vectors, then find right nullspace of M.
    M = sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in col] for col in columns])
    null_vecs = M.nullspace()
    rows: list[tuple[Fraction, ...]] = []
    for nv in null_vecs:
        row = vec_to_fracs(nv)
        # Clear denominators for cleaner equations.
        lcm_den = 1
        for x in row:
            lcm_den = lcm(lcm_den, x.denominator)
        rows.append(tuple(x * lcm_den for x in row))
    return tuple(rows)


def build_synchronized_lift(
    problem: Problem,
    realizations: dict[tuple[int, int], tuple[tuple[Fraction, ...], tuple[tuple[tuple[Fraction, ...], ...], ...], tuple[Fraction, ...]]],
) -> LiftedCertificate:
    """Assemble Review 65's lifted cone L from per-(guard, generator) realizations.

    `realizations[(i, j)] = (a_ij, (A_ij_0, ..., A_ij_{L-1}), u_ij)`.
    """
    dim = problem.dim
    n_guards = len(problem.guards)
    n_gens = len(problem.generators)
    n_fields = len(problem.fields)

    # Layout of auxiliary variables w:
    # - When n_gens == 1: omit x_0 copy (identify x_0 == x); w = (h_{0,0}, ..., h_{I-1,0}).
    # - When n_gens > 1: w = (x_0, ..., x_{J-1}, h_{0,0}, ..., h_{I-1,J-1}).
    include_split_x = n_gens > 1
    x_copy_offsets: list[int] = []
    offset = 0
    if include_split_x:
        for _ in range(n_gens):
            x_copy_offsets.append(offset)
            offset += dim

    h_offsets: dict[tuple[int, int], int] = {}
    h_dims: dict[tuple[int, int], int] = {}
    for j in range(n_gens):
        for i in range(n_guards):
            _, _, u_ij = realizations[(i, j)]
            h_offsets[(i, j)] = offset
            h_dims[(i, j)] = len(u_ij)
            offset += len(u_ij)

    n_aux = offset
    total_vars = dim + n_aux
    nonneg_start = n_gens * dim if include_split_x else 0
    nonneg_indices = tuple(range(nonneg_start, n_aux))

    equalities: list[tuple[Fraction, ...]] = []

    # Sum equations: x - sum_j x_j = 0 (when n_gens > 1).
    if include_split_x:
        for coord in range(dim):
            row = [Fraction(0)] * total_vars
            row[coord] = Fraction(1)
            for j in range(n_gens):
                row[dim + x_copy_offsets[j] + coord] = Fraction(-1)
            equalities.append(tuple(row))

    # Subspace equations N_ij (x_j, h_ij) = 0 for each pair (i, j).
    for j, v_j in enumerate(problem.generators):
        for i in range(n_guards):
            a_ij, As_ij, u_ij = realizations[(i, j)]
            m_ij = len(u_ij)
            basis = _synchronized_span_basis(problem.fields, v_j, As_ij, u_ij)
            null_rows = _exact_left_nullspace(basis, dim + m_ij)
            h_off = h_offsets[(i, j)]
            for nrow in null_rows:
                full = [Fraction(0)] * total_vars
                for coord in range(dim):
                    if include_split_x:
                        full[dim + x_copy_offsets[j] + coord] = nrow[coord]
                    else:
                        full[coord] = nrow[coord]
                for k in range(m_ij):
                    full[dim + h_off + k] = nrow[dim + k]
                equalities.append(tuple(full))

    # Explicit caller generator witnesses w^{(k)}.
    caller_witnesses: list[tuple[Fraction, ...]] = []
    for k, v_k in enumerate(problem.generators):
        w = [Fraction(0)] * n_aux
        if include_split_x:
            for coord in range(dim):
                w[x_copy_offsets[k] + coord] = v_k[coord]
        for i in range(n_guards):
            _, _, u_ik = realizations[(i, k)]
            h_off = h_offsets[(i, k)]
            for idx, val in enumerate(u_ik):
                w[h_off + idx] = val
        caller_witnesses.append(tuple(w))

    # Explicit field witness maps M_e (block diagonal).
    field_maps: list[tuple[tuple[Fraction, ...], ...]] = []
    for e in range(n_fields):
        M_e = _zero_mat(n_aux, n_aux)
        if include_split_x:
            F_e = problem.fields[e]
            for j in range(n_gens):
                x_off = x_copy_offsets[j]
                for r in range(dim):
                    for c in range(dim):
                        M_e[x_off + r][x_off + c] = F_e[r][c]
        for j in range(n_gens):
            for i in range(n_guards):
                _, As_ij, _ = realizations[(i, j)]
                A_e = As_ij[e]
                h_off = h_offsets[(i, j)]
                m_ij = h_dims[(i, j)]
                for r in range(m_ij):
                    for c in range(m_ij):
                        M_e[h_off + r][h_off + c] = A_e[r][c]
        field_maps.append(tuple(tuple(row) for row in M_e))

    return LiftedCertificate(
        equalities=tuple(equalities),
        n_public=dim,
        n_aux=n_aux,
        nonneg_indices=nonneg_indices,
        caller_witnesses=tuple(caller_witnesses),
        field_witness_maps=tuple(field_maps),
    )


def synthesize_single_field_lifted(
    hist,
    problem: Problem,
) -> tuple[LiftedCertificate | UncertifiedPositive | None, dict[tuple[int, int], str]]:
    """Run the Tier 0-3 constructor on every (guard, generator) pair of a single-field Problem."""
    assert len(problem.fields) == 1
    F_sp = sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in row] for row in problem.fields[0]])
    realizations: dict[tuple[int, int], tuple] = {}
    tiers: dict[tuple[int, int], str] = {}
    first_uncertified: UncertifiedPositive | None = None
    for j, v_j in enumerate(problem.generators):
        v_sp = sp.Matrix([sp.Rational(x.numerator, x.denominator) for x in v_j])
        for i, b_i in enumerate(problem.guards):
            b_sp = sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in b_i]])
            res = synthesize_scalar_realization(hist, F_sp, b_sp, v_sp)
            if res is None:
                return None, tiers
            if isinstance(res, UncertifiedPositive):
                if first_uncertified is None:
                    first_uncertified = res
                tiers[(i, j)] = "uncertified"
            else:
                realizations[(i, j)] = (res.a, (res.A,), res.u)
                tiers[(i, j)] = f"{res.tier}(d={res.dim})"
    if first_uncertified is not None:
        return first_uncertified, tiers
    lifted = build_synchronized_lift(problem, realizations)
    return lifted, tiers


# ---------------------------------------------------------------------------
# Concrete positive families (shared-slack public polyhedra + lifted systems)
# ---------------------------------------------------------------------------


def _rot_half_field(sign: int = 1) -> tuple[tuple[Fraction, ...], ...]:
    """Homogenized (rot/2 or rot^T/2) + drift on (x, y, t, lambda)."""
    c = Fraction(3, 10)
    s = Fraction(4 * sign, 10)
    return (
        (c, -s, Fraction(0), Fraction(0)),
        (s, c, Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(1), Fraction(1)),
        (Fraction(0), Fraction(0), Fraction(0), Fraction(1)),
    )


def _box_transition_for_rot_half(sign: int = 1) -> tuple[tuple[Fraction, ...], ...]:
    """Nonnegative 5x5 transition A on H q = (t+x, t-x, t+y, t-y, lambda)^T.

    For sign=+1 (rot/2):
      x' = (3x - 4y)/10, y' = (4x + 3y)/10, t' = t + lambda.
    For sign=-1 (rot^T/2):
      x' = (3x + 4y)/10, y' = (-4x + 3y)/10, t' = t + lambda.
    """
    # Using p_+ = t+x, p_- = t-x, q_+ = t+y, q_- = t-y:
    # t = (p_+ + p_-)/2, and unused 1 - 3/10 - 4/10 = 3/10 splits as 3/20 (p_+ + p_-).
    r = Fraction(3, 20)
    c = Fraction(3, 10)
    s = Fraction(4, 10)
    z = Fraction(0)
    one = Fraction(1)
    if sign == 1:
        return (
            (c + r, r, z, s, one),       # t'+x' = 3/10(t+x) + 4/10(t-y) + 3/10 t + lam
            (r, c + r, s, z, one),       # t'-x' = 3/10(t-x) + 4/10(t+y) + 3/10 t + lam
            (s + r, r, c, z, one),       # t'+y' = 4/10(t+x) + 3/10(t+y) + 3/10 t + lam
            (r, s + r, z, c, one),       # t'-y' = 4/10(t-x) + 3/10(t-y) + 3/10 t + lam
            (z, z, z, z, one),           # lam'  = lam
        )
    return (
        (c + r, r, s, z, one),           # t'+x' = 3/10(t+x) + 4/10(t+y) + 3/10 t + lam
        (r, c + r, z, s, one),           # t'-x' = 3/10(t-x) + 4/10(t-y) + 3/10 t + lam
        (r, s + r, c, z, one),           # t'+y' = 4/10(t-x) + 3/10(t+y) + 3/10 t + lam
        (s + r, r, z, c, one),           # t'-y' = 4/10(t+x) + 3/10(t-y) + 3/10 t + lam
        (z, z, z, z, one),               # lam'  = lam
    )


def build_flagship_family() -> tuple[Problem, PublicCertificate]:
    """Flagship unbounded damped-rotation caller family with two guards."""
    F = _rot_half_field(+1)
    guards = (
        (Fraction(-1), Fraction(0), Fraction(1), Fraction(0)),  # t - x >= 0
        (Fraction(1), Fraction(0), Fraction(1), Fraction(0)),   # t + x >= 0
    )
    bases = ((Fraction(1), Fraction(0), Fraction(2), Fraction(1)),)
    rays = ((Fraction(1), Fraction(0), Fraction(1), Fraction(0)),)
    # Exact H-rep of C = {(1 + s, 0, 2 + s) : s >= 0}:
    # y == 0, t - x == 1, x >= 1.
    caller_hrep = (
        (Fraction(0), Fraction(1), Fraction(0), Fraction(0)),    # y >= 0
        (Fraction(0), Fraction(-1), Fraction(0), Fraction(0)),   # -y >= 0
        (Fraction(-1), Fraction(0), Fraction(1), Fraction(-1)),  # t - x - 1 >= 0
        (Fraction(1), Fraction(0), Fraction(-1), Fraction(1)),   # x - t + 1 >= 0
        (Fraction(1), Fraction(0), Fraction(0), Fraction(-1)),   # x - 1 >= 0
    )
    problem = Problem(
        name="flagship_damped_rotation_ray",
        fields=(F,),
        guards=guards,
        bases=bases,
        rays=rays,
        mode="affine",
        coord_names=("x", "y", "t", "lambda"),
        caller_hrep=caller_hrep,
    )
    H = (
        (Fraction(1), Fraction(0), Fraction(1), Fraction(0)),   # p_+ = t + x
        (Fraction(-1), Fraction(0), Fraction(1), Fraction(0)),  # p_- = t - x
        (Fraction(0), Fraction(1), Fraction(1), Fraction(0)),   # q_+ = t + y
        (Fraction(0), Fraction(-1), Fraction(1), Fraction(0)),  # q_- = t - y
        (Fraction(0), Fraction(0), Fraction(0), Fraction(1)),   # lambda
    )
    A = _box_transition_for_rot_half(+1)
    D = (
        (Fraction(0), Fraction(1), Fraction(0), Fraction(0), Fraction(0)),  # t - x = p_-
        (Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0)),  # t + x = p_+
    )
    V = cols_to_mat(problem.generators, 4)
    U = frac_mat_mul(H, V)
    return problem, PublicCertificate(H=H, transitions=(A,), guard_weights=D, caller_openings=U)


def build_two_field_family() -> tuple[Problem, PublicCertificate]:
    """Two-field joint-closure family: rot/2 + drift and rot^T/2 + drift sharing the 5-row box."""
    base_prob, base_cert = build_flagship_family()
    F1 = _rot_half_field(+1)
    F2 = _rot_half_field(-1)
    problem = Problem(
        name="two_field_damped_rotations",
        fields=(F1, F2),
        guards=base_prob.guards,
        bases=base_prob.bases,
        rays=base_prob.rays,
        mode="affine",
        coord_names=base_prob.coord_names,
        caller_hrep=base_prob.caller_hrep,
    )
    A1 = _box_transition_for_rot_half(+1)
    A2 = _box_transition_for_rot_half(-1)
    cert = PublicCertificate(
        H=base_cert.H,
        transitions=(A1, A2),
        guard_weights=base_cert.guard_weights,
        caller_openings=base_cert.caller_openings,
    )
    return problem, cert


def build_lineality_family() -> tuple[Problem, PublicCertificate]:
    """Unbounded caller with no vertices: full rotating lineality space +-e_x, +-e_y plus ray +e_t."""
    rot = sp.Matrix([[3, -4], [4, 3]]) / 5
    drift = sp.Matrix([[1, 1], [0, 1]])
    F = mat_to_fracs(sp.diag(rot, drift))
    guards = ((Fraction(0), Fraction(0), Fraction(1), Fraction(0)),)  # t >= 0
    bases = ((Fraction(1), Fraction(0), Fraction(2), Fraction(1)),)   # base modulo lineality
    rays = (
        (Fraction(1), Fraction(0), Fraction(0), Fraction(0)),   # +e_x
        (Fraction(-1), Fraction(0), Fraction(0), Fraction(0)),  # -e_x
        (Fraction(0), Fraction(1), Fraction(0), Fraction(0)),   # +e_y
        (Fraction(0), Fraction(-1), Fraction(0), Fraction(0)),  # -e_y
        (Fraction(0), Fraction(0), Fraction(1), Fraction(0)),   # +e_t
    )
    caller_hrep = (
        (Fraction(0), Fraction(0), Fraction(1), Fraction(-2)),  # t >= 2 (free x, y)
    )
    problem = Problem(
        name="lineality_free_rotation_plane",
        fields=(F,),
        guards=guards,
        bases=bases,
        rays=rays,
        mode="affine",
        coord_names=("x", "y", "t", "lambda"),
        caller_hrep=caller_hrep,
    )
    H = (
        (Fraction(0), Fraction(0), Fraction(1), Fraction(0)),  # t >= 0
        (Fraction(0), Fraction(0), Fraction(0), Fraction(1)),  # lambda >= 0
    )
    A = (
        (Fraction(1), Fraction(1)),
        (Fraction(0), Fraction(1)),
    )
    D = ((Fraction(1), Fraction(0)),)
    U = frac_mat_mul(H, cols_to_mat(problem.generators, 4))
    return problem, PublicCertificate(H=H, transitions=(A,), guard_weights=D, caller_openings=U)


def build_square_99_public_certificate(hist_case: HistoricalCase) -> tuple[Problem, PublicCertificate]:
    """Explicit 102-row shared-slack affine-compatible certificate for square at N=99.

    Rows are L_k = x + k y + C(k, 2) z for 0 <= k <= 99, plus y + 99 z and z,
    matching Review 66 §size/§affine (linear-size affine realization for N=99).
    """
    problem = Problem(
        name="square_99_public_shared_slack",
        fields=(mat_to_fracs(hist_case.field),),
        guards=tuple(vec_to_fracs(g) for g in hist_case.guards),
        bases=tuple(vec_to_fracs(v) for v in hist_case.generators),
        mode="cone",
        coord_names=("x", "y", "z"),
    )
    N = 99
    H_rows: list[tuple[Fraction, ...]] = [
        (Fraction(1), Fraction(k), Fraction(comb(k, 2))) for k in range(N + 1)
    ]
    H_rows.append((Fraction(0), Fraction(1), Fraction(N)))  # y + 99 z
    H_rows.append((Fraction(0), Fraction(0), Fraction(1)))  # z
    m = len(H_rows)  # 102
    # Indices: L_0..L_99 are 0..99, (y + 99 z) is 100, z is 101 (m = N + 3 = 102).
    A = _zero_mat(m, m)
    for k in range(N):
        A[k][k + 1] = Fraction(1)
    # L_99(F(x,y,z)) = L_99(x+y, y+z, z) = L_99(x,y,z) + (y + 99 z).
    A[N][N] = Fraction(1)
    A[N][N + 1] = Fraction(1)
    # (y + 99 z)(F) = (y + 99 z) + z; z(F) = z.
    A[N + 1][N + 1] = Fraction(1)
    A[N + 1][N + 2] = Fraction(1)
    A[N + 2][N + 2] = Fraction(1)
    H = tuple(H_rows)
    D = (tuple(Fraction(1 if i == 0 else 0) for i in range(m)),)
    U = frac_mat_mul(H, cols_to_mat(problem.generators, 3))
    return problem, PublicCertificate(
        H=H,
        transitions=(tuple(tuple(row) for row in A),),
        guard_weights=D,
        caller_openings=U,
    )


def build_out_of_scope_positive_case() -> tuple[Problem, sp.Matrix, sp.Matrix, sp.Matrix]:
    """Positive scalar instance with irrational dominant root 1+sqrt(2) and negative recurrence coeff.

    Minimal polynomial: (X^2 - 2X - 1)(X - 1/2) = X^3 - (5/2) X^2 + 1/2.
    Roots: 1 + sqrt(2) ~= 2.414 (unique positive dominant), 1 - sqrt(2) ~= -0.414, 1/2 = 0.5.
    Recurrence: s_{n+3} = (5/2) s_{n+2} - (1/2) s_n, with s_0 = 5, s_1 = 5, s_2 = 8
    (exact sum of the positive Pell sequence 1, 3, 7, 17, ... and 4 * (1/2)^n, so all
    three roots are active and s_n > 0 for all n >= 0).
    """
    F_sp = sp.Matrix(
        [
            [0, 1, 0],
            [0, 0, 1],
            [sp.Rational(-1, 2), 0, sp.Rational(5, 2)],
        ]
    )
    b_sp = sp.Matrix([[1, 0, 0]])
    v_sp = sp.Matrix([5, 5, 8])
    prob = Problem(
        name="irrational_dominant_negative_recurrence",
        fields=(mat_to_fracs(F_sp),),
        guards=(vec_to_fracs(b_sp),),
        bases=(vec_to_fracs(v_sp),),
        mode="cone",
        coord_names=("s0", "s1", "s2"),
    )
    return prob, F_sp, b_sp, v_sp


def build_split_nonneg_square_case() -> tuple[Problem, sp.Matrix, sp.Matrix, sp.Matrix]:
    """Positive instance whose direct recurrence is irrational-dominant with a negative
    coefficient and negative F entry, yet period(poly)=2 gives F^2 >= 0 and F v >= 0.

    F = [[2, 1, 1], [1, 2, 1], [1, 1, -1]], b = e_1^T, v = e_1.
    Minimal polynomial: (X - 1)(X^2 - 2X - 5) = X^3 - 3X^2 - 3X + 5.
    F^2 = [[6, 5, 2], [5, 6, 2], [2, 2, 3]] >= 0 and F v = [2, 1, 1]^T >= 0, so both
    period-2 residues certify via Tier 3b.
    """
    F_sp = sp.Matrix(
        [
            [2, 1, 1],
            [1, 2, 1],
            [1, 1, -1],
        ]
    )
    b_sp = sp.Matrix([[1, 0, 0]])
    v_sp = sp.Matrix([1, 0, 0])
    prob = Problem(
        name="split_nonneg_square_tier3b",
        fields=(mat_to_fracs(F_sp),),
        guards=(vec_to_fracs(b_sp),),
        bases=(vec_to_fracs(v_sp),),
        mode="cone",
        coord_names=("u0", "u1", "u2"),
    )
    return prob, F_sp, b_sp, v_sp


# ---------------------------------------------------------------------------
# Isolated perturbation suite (public faces and lifted witnesses)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class PerturbationResult:
    name: str
    kind: str
    description: str
    expected_failing: tuple[str, ...]
    expected_passing: tuple[str, ...]
    check: CheckResult


def run_perturbations(
    flagship_prob: Problem,
    flagship_pub: PublicCertificate,
    flagship_lifted: LiftedCertificate,
    two_field_prob: Problem,
    two_field_pub: PublicCertificate,
) -> list[PerturbationResult]:
    """Run 7 isolated perturbations (4 public-face, 3 lifted-witness) and assert exact failure modes."""
    results: list[PerturbationResult] = []

    # 1. Public face: delete t - y >= 0 -> breaks closure only.
    H_no_t_minus_y = tuple(row for idx, row in enumerate(flagship_pub.H) if idx != 3)
    res_closure = check_public_certificate(flagship_prob, PublicCertificate(H=H_no_t_minus_y))
    results.append(
        PerturbationResult(
            name="public_delete_t_minus_y",
            kind="public-face",
            description="Delete t - y >= 0 from flagship 5-row box",
            expected_failing=("field_closure[0]",),
            expected_passing=(
                "nonempty",
                "caller_inclusion",
                "caller_hv_consistent",
                "recession_inclusion",
                "guard[0]",
                "guard[1]",
            ),
            check=res_closure,
        )
    )

    # 2. Public face: add 4t - 5x >= 0 -> breaks caller ray only (base passes; s=4 fails).
    H_tight_ray = flagship_pub.H + ((Fraction(-5), Fraction(0), Fraction(4), Fraction(0)),)
    res_ray = check_public_certificate(flagship_prob, PublicCertificate(H=H_tight_ray))
    results.append(
        PerturbationResult(
            name="public_add_4t_minus_5x",
            kind="public-face",
            description="Add 4t - 5x >= 0 (base passes, caller ray (1,0,1,0) fails)",
            expected_failing=("caller_inclusion", "recession_inclusion"),
            expected_passing=(
                "nonempty",
                "caller_hv_consistent",
                "field_closure[0]",
                "guard[0]",
                "guard[1]",
            ),
            check=res_ray,
        )
    )

    # 3. Public face: replace t + x >= 0 by 5t + 4x >= 0 -> breaks guard[1] (t + x >= 0) only.
    H_wide_guard = (
        (Fraction(4), Fraction(0), Fraction(5), Fraction(0)),  # 5t + 4x >= 0
        *flagship_pub.H[1:],
    )
    res_guard = check_public_certificate(flagship_prob, PublicCertificate(H=H_wide_guard))
    results.append(
        PerturbationResult(
            name="public_replace_guard_5t_plus_4x",
            kind="public-face",
            description="Replace t + x >= 0 by 5t + 4x >= 0 (point (-5/4,0,1,1) violates guard t + x >= 0)",
            expected_failing=("guard[1]",),
            expected_passing=(
                "nonempty",
                "caller_inclusion",
                "caller_hv_consistent",
                "recession_inclusion",
                "field_closure[0]",
                "guard[0]",
            ),
            check=res_guard,
        )
    )

    # 4. Two-field asymmetric public face: replace t+x>=0, t+y>=0 with 3t+5x>=0, 2t+5y>=0
    #    -> caller, rays, guards, and F_1 closure ALL pass; ONLY F_2 closure fails!
    H_asym = (
        (Fraction(5), Fraction(0), Fraction(3), Fraction(0)),   # 3t + 5x >= 0
        (Fraction(-1), Fraction(0), Fraction(1), Fraction(0)),  # t - x >= 0
        (Fraction(0), Fraction(5), Fraction(2), Fraction(0)),   # 2t + 5y >= 0
        (Fraction(0), Fraction(-1), Fraction(1), Fraction(0)),  # t - y >= 0
        (Fraction(0), Fraction(0), Fraction(0), Fraction(1)),   # lambda >= 0
    )
    res_f2 = check_public_certificate(two_field_prob, PublicCertificate(H=H_asym))
    results.append(
        PerturbationResult(
            name="public_two_field_asymmetric_box",
            kind="public-face",
            description="Asymmetric box 3t+5x>=0, 2t+5y>=0: F_1 closure holds, F_2 closure fails",
            expected_failing=("field_closure[1]",),
            expected_passing=(
                "nonempty",
                "caller_inclusion",
                "caller_hv_consistent",
                "recession_inclusion",
                "field_closure[0]",
                "guard[0]",
                "guard[1]",
            ),
            check=res_f2,
        )
    )

    # 4b. Witness-algebra independence control: corrupt A in flagship_pub while keeping H valid.
    #     Proves witness_identities catches bad A while public QF_LRA closure checks F directly.
    bad_A = [list(row) for row in flagship_pub.transitions[0]]
    bad_A[0][0] += Fraction(1)
    res_bad_A = check_public_certificate(
        flagship_prob,
        PublicCertificate(
            H=flagship_pub.H,
            transitions=(tuple(tuple(row) for row in bad_A),),
            guard_weights=flagship_pub.guard_weights,
            caller_openings=flagship_pub.caller_openings,
        ),
    )
    results.append(
        PerturbationResult(
            name="public_corrupt_shared_slack_A_only",
            kind="witness-algebra",
            description="Add 1 to A[0,0] with H unchanged (witness_identities fails; public QF_LRA still passes)",
            expected_failing=("witness_identities",),
            expected_passing=(
                "nonempty",
                "caller_inclusion",
                "caller_hv_consistent",
                "recession_inclusion",
                "field_closure[0]",
                "guard[0]",
                "guard[1]",
            ),
            check=res_bad_A,
        )
    )

    # 5. Lifted witness: perturb caller witness for base v (shift first nonneg coordinate by -1).
    bad_w0 = list(flagship_lifted.caller_witnesses[0])
    k0 = flagship_lifted.nonneg_indices[0]
    bad_w0[k0] -= Fraction(1)
    lifted_bad_caller = LiftedCertificate(
        equalities=flagship_lifted.equalities,
        n_public=flagship_lifted.n_public,
        n_aux=flagship_lifted.n_aux,
        nonneg_indices=flagship_lifted.nonneg_indices,
        caller_witnesses=(tuple(bad_w0),) + flagship_lifted.caller_witnesses[1:],
        field_witness_maps=flagship_lifted.field_witness_maps,
    )
    res_lifted_caller = check_lifted_certificate(flagship_prob, lifted_bad_caller)
    results.append(
        PerturbationResult(
            name="lifted_perturb_caller_witness",
            kind="lifted-witness",
            description="Subtract 1 from first nonnegative coordinate of base caller witness w^(0)",
            expected_failing=("caller_inclusion",),
            expected_passing=(
                "nonempty",
                "caller_hv_consistent",
                "recession_inclusion",
                "field_closure[0]",
                "guard[0]",
                "guard[1]",
            ),
            check=res_lifted_caller,
        )
    )

    # 6. Lifted witness: perturb child update map M_0 (add 1 to one entry in a realization block).
    M0 = [list(row) for row in flagship_lifted.field_witness_maps[0]]
    M0[k0][k0] += Fraction(1)
    lifted_bad_update = LiftedCertificate(
        equalities=flagship_lifted.equalities,
        n_public=flagship_lifted.n_public,
        n_aux=flagship_lifted.n_aux,
        nonneg_indices=flagship_lifted.nonneg_indices,
        caller_witnesses=flagship_lifted.caller_witnesses,
        field_witness_maps=(tuple(tuple(row) for row in M0),),
    )
    res_lifted_update = check_lifted_certificate(flagship_prob, lifted_bad_update)
    # Independently verify in exact Fraction arithmetic that the reported (point, parent_witness)
    # satisfies every parent equality and nonnegativity constraint while its mutated child violates
    # every reported child equality (with active coordinate w[k0] > 0).
    upd_status, upd_info = res_lifted_update.obligations["field_closure[0]"]
    assert upd_status == "fail" and upd_info is not None
    upd_pt = tuple(_parse_frac(x) for x in upd_info["point"])
    upd_wit = tuple(_parse_frac(x) for x in upd_info["parent_witness"])
    assert upd_wit[k0] > 0, f"Expected active mutated witness coord w[{k0}] > 0, got {upd_wit[k0]}"
    assert all(frac_dot(row, upd_pt + upd_wit) == 0 for row in lifted_bad_update.equalities)
    assert all(upd_wit[k] >= 0 for k in lifted_bad_update.nonneg_indices)
    upd_child_pt = frac_mat_vec(flagship_prob.fields[0], upd_pt)
    upd_child_wit = frac_mat_vec(lifted_bad_update.field_witness_maps[0], upd_wit)
    assert upd_info["violated_equalities"], "Expected at least one violated child equality"
    assert all(
        frac_dot(lifted_bad_update.equalities[r], upd_child_pt + upd_child_wit) != 0
        for r in upd_info["violated_equalities"]
    )
    results.append(
        PerturbationResult(
            name="lifted_perturb_child_update",
            kind="lifted-witness",
            description="Add 1 to diagonal entry M_0[k0, k0] of lifted child update map",
            expected_failing=("field_closure[0]",),
            expected_passing=(
                "nonempty",
                "caller_inclusion",
                "caller_hv_consistent",
                "recession_inclusion",
                "guard[0]",
                "guard[1]",
            ),
            check=res_lifted_update,
        )
    )

    # 7. Lifted subspace: drop subspace equations linking guard slacks to h -> both guards fail.
    sum_eqs_only = flagship_lifted.equalities[: flagship_prob.dim]
    lifted_dropped_subspace = LiftedCertificate(
        equalities=sum_eqs_only,
        n_public=flagship_lifted.n_public,
        n_aux=flagship_lifted.n_aux,
        nonneg_indices=flagship_lifted.nonneg_indices,
        caller_witnesses=flagship_lifted.caller_witnesses,
        field_witness_maps=flagship_lifted.field_witness_maps,
    )
    res_lifted_guard = check_lifted_certificate(flagship_prob, lifted_dropped_subspace)
    results.append(
        PerturbationResult(
            name="lifted_drop_subspace_equalities",
            kind="lifted-subspace",
            description="Drop synchronized-span equalities N_ij (keep sum x = x_0 + x_1 and h >= 0)",
            expected_failing=("guard[0]", "guard[1]"),
            expected_passing=(
                "nonempty",
                "caller_inclusion",
                "caller_hv_consistent",
                "recession_inclusion",
                "field_closure[0]",
            ),
            check=res_lifted_guard,
        )
    )

    for pert in results:
        actual_failed = set(pert.check.failed_names())
        exp_failed = set(pert.expected_failing)
        exp_passing = set(pert.expected_passing)
        if actual_failed != exp_failed:
            raise AssertionError(
                f"Perturbation {pert.name}: expected failing {sorted(exp_failed)}, "
                f"got {sorted(actual_failed)}; details={pert.check.obligations}"
            )
        for p_name in exp_passing:
            st, info = pert.check.obligations[p_name]
            if st != "pass":
                raise AssertionError(f"Perturbation {pert.name}: expected {p_name} to pass, got {st} ({info})")

    return results


# ---------------------------------------------------------------------------
# Negative case classification (unsafe vs safe-but-untypable)
# ---------------------------------------------------------------------------


def find_first_violation(
    field_sp: sp.Matrix,
    guards: Sequence[sp.Matrix],
    generators: Sequence[sp.Matrix],
    limit: int = 200,
) -> tuple[int, int, int, Fraction] | None:
    """Return (step n, guard_idx, gen_idx, slack) for the first negative slack up to `limit`."""
    for j, v in enumerate(generators):
        cur = v
        for n in range(limit + 1):
            for i, b in enumerate(guards):
                val = to_fraction((b * cur)[0])
                if val < 0:
                    return (n, i, j, val)
            cur = field_sp * cur
    return None


# ---------------------------------------------------------------------------
# Main runner and deterministic data dump
# ---------------------------------------------------------------------------


def _parse_frac(s: str) -> Fraction:
    if not isinstance(s, str):
        raise TypeError(f"Expected rational string, got {type(s).__name__}")
    return Fraction(s)


def _array(value) -> list:
    # Iterating a string or object as a row could silently turn it into coefficients.
    if not isinstance(value, list):
        raise TypeError(f"Expected JSON array, got {type(value).__name__}")
    return value


def _parse_mat(rows) -> tuple[tuple[Fraction, ...], ...]:
    return tuple(tuple(_parse_frac(x) for x in _array(row)) for row in _array(rows))


def serialize_problem(prob: Problem) -> dict:
    return {
        "name": prob.name,
        "mode": prob.mode,
        "coord_names": list(prob.coord_names),
        "fields": [fmt_mat(F) for F in prob.fields],
        "guards": fmt_mat(prob.guards),
        "bases": fmt_mat(prob.bases),
        "rays": fmt_mat(prob.rays),
        "caller_hrep": fmt_mat(prob.caller_hrep) if prob.caller_hrep is not None else None,
    }


def deserialize_problem(data: dict) -> Problem:
    return Problem(
        name=data["name"],
        mode=data["mode"],
        coord_names=tuple(_array(data["coord_names"])),
        fields=tuple(_parse_mat(F) for F in _array(data["fields"])),
        guards=_parse_mat(data["guards"]),
        bases=_parse_mat(data["bases"]),
        rays=_parse_mat(data["rays"]),
        caller_hrep=_parse_mat(data["caller_hrep"]) if data["caller_hrep"] is not None else None,
    )


def serialize_public_certificate(cert: PublicCertificate) -> dict:
    return {
        "H": fmt_mat(cert.H),
        "transitions": [fmt_mat(A) for A in cert.transitions] if cert.transitions is not None else None,
        "guard_weights": fmt_mat(cert.guard_weights) if cert.guard_weights is not None else None,
        "caller_openings": fmt_mat(cert.caller_openings) if cert.caller_openings is not None else None,
    }


def deserialize_public_certificate(data: dict) -> PublicCertificate:
    return PublicCertificate(
        H=_parse_mat(data["H"]),
        transitions=(
            tuple(_parse_mat(A) for A in _array(data["transitions"]))
            if data["transitions"] is not None
            else None
        ),
        guard_weights=_parse_mat(data["guard_weights"]) if data["guard_weights"] is not None else None,
        caller_openings=_parse_mat(data["caller_openings"]) if data["caller_openings"] is not None else None,
    )


def serialize_lifted_certificate(lifted: LiftedCertificate) -> dict:
    return {
        "n_public": lifted.n_public,
        "n_aux": lifted.n_aux,
        "nonneg_indices": list(lifted.nonneg_indices),
        "equalities": fmt_mat(lifted.equalities),
        "caller_witnesses": fmt_mat(lifted.caller_witnesses),
        "field_witness_maps": [fmt_mat(M) for M in lifted.field_witness_maps],
    }


def deserialize_lifted_certificate(data: dict) -> LiftedCertificate:
    for key in ("n_public", "n_aux"):
        if type(data[key]) is not int:
            raise TypeError(f"Expected integer {key}")
    return LiftedCertificate(
        n_public=data["n_public"],
        n_aux=data["n_aux"],
        nonneg_indices=tuple(_array(data["nonneg_indices"])),
        equalities=_parse_mat(data["equalities"]),
        caller_witnesses=_parse_mat(data["caller_witnesses"]),
        field_witness_maps=tuple(_parse_mat(M) for M in _array(data["field_witness_maps"])),
    )


def _unique_object(pairs: list[tuple[str, object]]) -> dict:
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"Duplicate JSON key {key!r}")
        result[key] = value
    return result


def verify_dump(report: dict) -> list[str]:
    """Return all certificate failures, including invalid entries that could not be checked."""
    if not isinstance(report, dict):
        raise ValueError("Expected a JSON object")
    failures = []
    for section, decode, check in (
        ("public_certificates", deserialize_public_certificate, check_public_certificate),
        ("lifted_certificates", deserialize_lifted_certificate, check_lifted_certificate),
    ):
        entries = report.get(section)
        if not isinstance(entries, dict) or not entries:
            failures.append(f"Expected a nonempty {section} object")
            continue
        for name, entry in entries.items():
            label = f"{section}[{name!r}]"
            try:
                problem = deserialize_problem(entry["problem"])
                result = check(problem, decode(entry["certificate"]))
            except (KeyError, TypeError, ValueError, ZeroDivisionError, RuntimeError) as exc:
                failures.append(f"{label}: {exc}")
                continue
            if not result.ok:
                failures.append(f"{label}: failed {', '.join(result.failed_names())}")
    return failures


def _problem_from_historical(case: HistoricalCase) -> Problem:
    F = mat_to_fracs(case.field)
    guards = tuple(vec_to_fracs(g) for g in case.guards)
    if case.mode == "affine":
        bases = tuple(vec_to_fracs(v) for v in case.generators if to_fraction(v[-1, 0]) == 1)
        rays = tuple(vec_to_fracs(v) for v in case.generators if to_fraction(v[-1, 0]) == 0)
        return Problem(name=case.name, fields=(F,), guards=guards, bases=bases, rays=rays, mode="affine")
    return Problem(
        name=case.name,
        fields=(F,),
        guards=guards,
        bases=tuple(vec_to_fracs(v) for v in case.generators),
        rays=(),
        mode="cone",
    )


def run_all(dump_json: bool = False) -> dict:
    # 0. Exactness guard self-checks (reject float and bool).
    for bad_val in (0.5, True):
        try:
            to_fraction(bad_val)
        except TypeError:
            pass
        else:
            raise AssertionError(f"to_fraction failed to reject {bad_val!r}")

    hist = load_historical_module()
    hist_cases = record_historical_cases(hist)

    ledger: list[dict] = []
    uncertified_positives: list[dict] = []
    serialized_public_certs: dict[str, dict] = {}
    serialized_lifted_certs: dict[str, dict] = {}

    # 1. Process all 16 dynamically recorded historical cases.
    square_99_case = None
    for case in hist_cases:
        prob = _problem_from_historical(case)
        if case.name == "square_99":
            square_99_case = case
        if case.scalar_verdict:
            lifted, tiers = synthesize_single_field_lifted(hist, prob)
            if lifted is None:
                raise AssertionError(f"Constructor returned None on positive historical case {case.name}")
            if isinstance(lifted, UncertifiedPositive):
                uncertified_positives.append({"name": case.name, "reason": lifted.reason})
                ledger.append(
                    {
                        "name": case.name,
                        "source": "historical",
                        "mode": case.mode,
                        "scalar_covers": True,
                        "classification": "uncertified_positive",
                        "reason": lifted.reason,
                    }
                )
            else:
                chk = check_lifted_certificate(prob, lifted)
                if not chk.ok:
                    raise AssertionError(f"Independent checker rejected {case.name}: {chk.obligations}")
                serialized_lifted_certs[case.name] = {
                    "problem": serialize_problem(prob),
                    "certificate": serialize_lifted_certificate(lifted),
                }
                ledger.append(
                    {
                        "name": case.name,
                        "source": "historical",
                        "mode": case.mode,
                        "scalar_covers": True,
                        "classification": "certified_positive",
                        "lifted_aux_dim": lifted.n_aux,
                        "lifted_equalities": len(lifted.equalities),
                        "tiers": {f"{i},{j}": t for (i, j), t in tiers.items()},
                        "independent_check": "pass",
                    }
                )
        else:
            viol = find_first_violation(case.field, case.guards, case.generators, limit=200)
            if viol is not None:
                n_star, g_i, v_j, slack = viol
                classification = "negative_unsafe"
                detail = f"guard[{g_i}] on gen[{v_j}] = {fmt_frac(slack)} at step n={n_star}"
            else:
                # Verify increasing-margin prefix explicitly (n=0..50 all >= n+1).
                if case.name == "increasing_margin":
                    cur = case.generators[0]
                    for n in range(51):
                        s_n = to_fraction((case.guards[0] * cur)[0])
                        assert s_n >= n + 1, f"Expected s_{n} >= {n+1}, got {s_n}"
                        cur = case.field * cur
                classification = "negative_safe_untypable"
                detail = "no negative slack found through n=200; spectral obstruction rules out any rational polyhedral typing"
            ledger.append(
                {
                    "name": case.name,
                    "source": "historical",
                    "mode": case.mode,
                    "scalar_covers": False,
                    "classification": classification,
                    "detail": detail,
                }
            )

    # 2. Cross-check compact 102-row public shared-slack certificate for square_99.
    assert square_99_case is not None
    sq_prob, sq_pub = build_square_99_public_certificate(square_99_case)
    sq_chk = check_public_certificate(sq_prob, sq_pub)
    if not sq_chk.ok:
        raise AssertionError(f"square_99 public shared-slack check failed: {sq_chk.obligations}")
    serialized_public_certs[sq_prob.name] = {
        "problem": serialize_problem(sq_prob),
        "certificate": serialize_public_certificate(sq_pub),
    }

    # 3. Concrete positive families: flagship, two-field, lineality.
    flag_prob, flag_pub = build_flagship_family()
    flag_scalar = hist.covers(
        sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in r] for r in flag_prob.fields[0]]),
        [sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in g]]) for g in flag_prob.guards],
        [sp.Matrix([sp.Rational(x.numerator, x.denominator) for x in v]) for v in flag_prob.generators],
    )
    assert flag_scalar is True
    flag_pub_chk = check_public_certificate(flag_prob, flag_pub)
    if not flag_pub_chk.ok:
        raise AssertionError(f"Flagship public check failed: {flag_pub_chk.obligations}")
    serialized_public_certs[flag_prob.name] = {
        "problem": serialize_problem(flag_prob),
        "certificate": serialize_public_certificate(flag_pub),
    }
    flag_lifted, flag_tiers = synthesize_single_field_lifted(hist, flag_prob)
    assert isinstance(flag_lifted, LiftedCertificate)
    flag_lifted_chk = check_lifted_certificate(flag_prob, flag_lifted)
    if not flag_lifted_chk.ok:
        raise AssertionError(f"Flagship lifted check failed: {flag_lifted_chk.obligations}")
    serialized_lifted_certs[flag_prob.name] = {
        "problem": serialize_problem(flag_prob),
        "certificate": serialize_lifted_certificate(flag_lifted),
    }
    incl_ok, incl_info = check_projection_inclusion(flag_prob, flag_lifted, flag_pub)
    # The synthesized lifted cone and the 5-row box are both valid typings; the lifted
    # cone is strictly larger in y because no guard directly constrains y.
    assert not incl_ok and incl_info is not None
    ledger.append(
        {
            "name": flag_prob.name,
            "source": "new_family",
            "mode": flag_prob.mode,
            "scalar_covers": True,
            "classification": "certified_positive",
            "public_rows": len(flag_pub.H),
            "lifted_aux_dim": flag_lifted.n_aux,
            "lifted_equalities": len(flag_lifted.equalities),
            "lifted_witness_outside_5row_box": incl_info["point"],
            "tiers": {f"{i},{j}": t for (i, j), t in flag_tiers.items()},
            "independent_check": "pass",
        }
    )

    two_prob, two_pub = build_two_field_family()
    # Scalar covers applies to each field individually (necessary, not sufficient for joint typing).
    per_field_scalar = [
        hist.covers(
            sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in r] for r in F]),
            [sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in g]]) for g in two_prob.guards],
            [sp.Matrix([sp.Rational(x.numerator, x.denominator) for x in v]) for v in two_prob.generators],
        )
        for F in two_prob.fields
    ]
    assert per_field_scalar == [True, True]
    two_pub_chk = check_public_certificate(two_prob, two_pub)
    if not two_pub_chk.ok:
        raise AssertionError(f"Two-field public check failed: {two_pub_chk.obligations}")
    serialized_public_certs[two_prob.name] = {
        "problem": serialize_problem(two_prob),
        "certificate": serialize_public_certificate(two_pub),
    }
    ledger.append(
        {
            "name": two_prob.name,
            "source": "new_family",
            "mode": two_prob.mode,
            "scalar_covers": "per-field [True, True] (multi-field joint closure certified directly)",
            "classification": "certified_positive_multifield",
            "public_rows": len(two_pub.H),
            "independent_check": "pass",
        }
    )

    lin_prob, lin_pub = build_lineality_family()
    lin_scalar = hist.covers(
        sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in r] for r in lin_prob.fields[0]]),
        [sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in g]]) for g in lin_prob.guards],
        [sp.Matrix([sp.Rational(x.numerator, x.denominator) for x in v]) for v in lin_prob.generators],
    )
    assert lin_scalar is True
    lin_pub_chk = check_public_certificate(lin_prob, lin_pub)
    if not lin_pub_chk.ok:
        raise AssertionError(f"Lineality public check failed: {lin_pub_chk.obligations}")
    serialized_public_certs[lin_prob.name] = {
        "problem": serialize_problem(lin_prob),
        "certificate": serialize_public_certificate(lin_pub),
    }
    lin_lifted, lin_tiers = synthesize_single_field_lifted(hist, lin_prob)
    assert isinstance(lin_lifted, LiftedCertificate)
    lin_lifted_chk = check_lifted_certificate(lin_prob, lin_lifted)
    if not lin_lifted_chk.ok:
        raise AssertionError(f"Lineality lifted check failed: {lin_lifted_chk.obligations}")
    serialized_lifted_certs[lin_prob.name] = {
        "problem": serialize_problem(lin_prob),
        "certificate": serialize_lifted_certificate(lin_lifted),
    }
    lin_incl_ok, lin_incl_info = check_projection_inclusion(lin_prob, lin_lifted, lin_pub)
    if not lin_incl_ok:
        raise AssertionError(f"Lineality lifted cone not inside public polyhedron: {lin_incl_info}")
    ledger.append(
        {
            "name": lin_prob.name,
            "source": "new_family",
            "mode": lin_prob.mode,
            "scalar_covers": True,
            "classification": "certified_positive",
            "public_rows": len(lin_pub.H),
            "lifted_aux_dim": lin_lifted.n_aux,
            "lifted_equalities": len(lin_lifted.equalities),
            "tiers": {f"{i},{j}": t for (i, j), t in lin_tiers.items()},
            "independent_check": "pass",
        }
    )

    # 3b. Residue-split Tier 3b control: direct recurrence is irrational-dominant with
    #     negative coefficient and negative F entry, yet period(poly)=2 gives F^2 >= 0, F v >= 0.
    split_prob, split_F, split_b, split_v = build_split_nonneg_square_case()
    assert hist.covers(split_F, [split_b], [split_v]) is True
    split_lifted, split_tiers = synthesize_single_field_lifted(hist, split_prob)
    assert isinstance(split_lifted, LiftedCertificate), f"Expected residue-split lift, got {split_lifted!r}"
    split_chk = check_lifted_certificate(split_prob, split_lifted)
    if not split_chk.ok:
        raise AssertionError(f"split_nonneg_square_tier3b lifted check failed: {split_chk.obligations}")
    serialized_lifted_certs[split_prob.name] = {
        "problem": serialize_problem(split_prob),
        "certificate": serialize_lifted_certificate(split_lifted),
    }
    ledger.append(
        {
            "name": split_prob.name,
            "source": "new_family",
            "mode": split_prob.mode,
            "scalar_covers": True,
            "classification": "certified_positive",
            "lifted_aux_dim": split_lifted.n_aux,
            "lifted_equalities": len(split_lifted.equalities),
            "tiers": {f"{i},{j}": t for (i, j), t in split_tiers.items()},
            "independent_check": "pass",
        }
    )

    # 4. Out-of-scope positive case (irrational dominant root + negative recurrence coefficient).
    oos_prob, oos_F, oos_b, oos_v = build_out_of_scope_positive_case()
    oos_scalar = hist.covers(oos_F, [oos_b], [oos_v])
    assert oos_scalar is True
    oos_res, _ = synthesize_single_field_lifted(hist, oos_prob)
    assert isinstance(oos_res, UncertifiedPositive), f"Expected UncertifiedPositive, got {oos_res!r}"
    uncertified_positives.append({"name": oos_prob.name, "reason": oos_res.reason})
    ledger.append(
        {
            "name": oos_prob.name,
            "source": "scope_boundary",
            "mode": oos_prob.mode,
            "scalar_covers": True,
            "classification": "uncertified_positive",
            "reason": oos_res.reason,
        }
    )

    # 4a. Regression check on expected historical certification set and single uncertified case.
    expected_hist_certified = {
        "halved_rotation",
        "caller_cancellation",
        "guard_cancellation",
        "flip_positive",
        "third_periodic",
        "shift_positive",
        "square_99",
        "fibonacci",
        "complex_repeated_transient",
    }
    actual_hist_certified = {
        row["name"]
        for row in ledger
        if row["source"] == "historical" and row["classification"] == "certified_positive"
    }
    assert actual_hist_certified == expected_hist_certified, (
        f"Historical certified mismatch: actual={sorted(actual_hist_certified)} "
        f"expected={sorted(expected_hist_certified)}"
    )
    assert [item["name"] for item in uncertified_positives] == [
        "irrational_dominant_negative_recurrence"
    ], f"Unexpected uncertified positives: {uncertified_positives}"

    # 4b. Boundary negative controls on checker and constructor precedence:
    #     - Negative guard after an uncertified positive guard must return None, not UncertifiedPositive.
    oos_with_bad_guard = Problem(
        name="oos_plus_negative_guard",
        fields=oos_prob.fields,
        guards=oos_prob.guards + ((Fraction(-1), Fraction(0), Fraction(0)),),
        bases=oos_prob.bases,
        mode="cone",
    )
    neg_res, _ = synthesize_single_field_lifted(hist, oos_with_bad_guard)
    assert neg_res is None, f"Negative guard masked by UncertifiedPositive: {neg_res!r}"

    #     - Checker boundary rejects float witnesses/coefficients directly (not only to_fraction).
    float_pub = PublicCertificate(H=((1.0, 0, 1, 0), *flag_pub.H[1:]))  # type: ignore[arg-type]
    try:
        check_public_certificate(flag_prob, float_pub)
    except TypeError:
        pass
    else:
        raise AssertionError("check_public_certificate failed to reject float entry in H")

    float_lifted = LiftedCertificate(
        equalities=flag_lifted.equalities,
        n_public=flag_lifted.n_public,
        n_aux=flag_lifted.n_aux,
        nonneg_indices=flag_lifted.nonneg_indices,
        caller_witnesses=(
            (float(2**53),) + flag_lifted.caller_witnesses[0][1:],  # type: ignore[operator]
            *flag_lifted.caller_witnesses[1:],
        ),
        field_witness_maps=flag_lifted.field_witness_maps,
    )
    try:
        check_lifted_certificate(flag_prob, float_lifted)
    except TypeError:
        pass
    else:
        raise AssertionError("check_lifted_certificate failed to reject float caller witness")

    #     - Lifted checker rejects caller_hrep containing points outside V(C).
    hrep_mismatch_prob = Problem(
        name="lifted_hrep_mismatch_control",
        fields=(((Fraction(1), Fraction(0)), (Fraction(0), Fraction(1))),),
        guards=((Fraction(1), Fraction(0)),),
        bases=((Fraction(0), Fraction(1)),),
        rays=(),
        mode="affine",
        caller_hrep=((Fraction(1), Fraction(1)),),  # x >= -1, not covered by base x = 0 alone
    )
    hrep_mismatch_lift = LiftedCertificate(
        equalities=((Fraction(1), Fraction(0), Fraction(0)),),  # x = 0
        n_public=2,
        n_aux=1,
        nonneg_indices=(0,),
        caller_witnesses=((Fraction(0),),),
        field_witness_maps=(((Fraction(1),),),),
    )
    hrep_mismatch_chk = check_lifted_certificate(hrep_mismatch_prob, hrep_mismatch_lift)
    assert not hrep_mismatch_chk.ok and hrep_mismatch_chk.failed_names() == ["caller_hv_consistent"], (
        f"Expected caller_hv_consistent failure, got {hrep_mismatch_chk.obligations}"
    )

    # Round-trip the flagship certificates through the same decoder as --verify-dump.
    name = flag_prob.name
    sample = {
        "public_certificates": {name: serialized_public_certs[name]},
        "lifted_certificates": {name: serialized_lifted_certs[name]},
    }
    replay = json.loads(json.dumps(sample), object_pairs_hook=_unique_object)
    assert verify_dump(replay) == []

    # 5. Perturbation negative controls.
    perturbations = run_perturbations(flag_prob, flag_pub, flag_lifted, two_prob, two_pub)

    # Run the extra queries last so they cannot change Z3's choice of counterexamples.
    # A bad public opening must not hide a bad lifted witness in the same dump.
    replay["public_certificates"][name]["certificate"]["caller_openings"][0][0] = "-1"
    replay["lifted_certificates"][name]["certificate"]["caller_witnesses"][0][0] = "-1"
    assert verify_dump(replay) == [
        f"public_certificates[{name!r}]: failed witness_identities",
        f"lifted_certificates[{name!r}]: failed caller_inclusion",
    ]

    report = {
        "historical_total": len(hist_cases),
        "historical_positives": sum(1 for c in hist_cases if c.scalar_verdict),
        "historical_certified": sum(
            1 for row in ledger if row["source"] == "historical" and row["classification"] == "certified_positive"
        ),
        "square_99_public_rows": len(sq_pub.H),
        "uncertified_positives": uncertified_positives,
        "public_certificates": serialized_public_certs,
        "lifted_certificates": serialized_lifted_certs,
        "ledger": ledger,
        "perturbations": [
            {
                "name": p.name,
                "kind": p.kind,
                "description": p.description,
                "failed": p.check.failed_names(),
                "passed": [k for k, (st, _) in p.check.obligations.items() if st == "pass"],
                "counterexamples": {
                    k: info for k, (st, info) in p.check.obligations.items() if st != "pass"
                },
            }
            for p in perturbations
        ],
    }

    if dump_json:
        print(json.dumps(report, indent=2))
    else:
        print(
            f"Historical cases recorded: {report['historical_total']} "
            f"({report['historical_certified']}/{report['historical_positives']} positives certified independently)."
        )
        print(
            f"New families certified: flagship (5-row public box + {flag_lifted.n_aux}-aux lifted cone), "
            f"two-field joint closure (5-row public box), lineality (2-row public + {lin_lifted.n_aux}-aux lifted cone), "
            f"split_nonneg_square_tier3b ({split_lifted.n_aux}-aux lifted cone), "
            f"square_99 public shared-slack ({len(sq_pub.H)} rows)."
        )
        print(f"Uncertified positive cases ({len(uncertified_positives)}):")
        for item in uncertified_positives:
            print(f"  - {item['name']}: {item['reason']}")
        print(f"Isolated perturbations verified ({len(perturbations)}):")
        for p in report["perturbations"]:
            print(f"  - {p['name']} [{p['kind']}]: failed={p['failed']} passed={p['passed']}")
            for ob, cex in p["counterexamples"].items():
                print(f"      {ob}: {cex}")
    return report


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument(
        "--dump",
        action="store_true",
        help="Emit deterministic JSON with all matrices, equations, ledger entries, and perturbation counterexamples.",
    )
    modes.add_argument(
        "--verify-dump", type=Path, metavar="PATH",
        help="Check every saved public and lifted certificate against its problem without synthesis.",
    )
    args = parser.parse_args()
    if args.verify_dump is None:
        run_all(dump_json=args.dump)
        return

    path = args.verify_dump
    try:
        report = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=_unique_object)
        failures = verify_dump(report)
    except (OSError, ValueError) as exc:
        raise SystemExit(f"{path}: {exc}") from exc
    if failures:
        raise SystemExit("\n".join(failures))
    print(
        f"Verified {len(report['public_certificates'])} public and "
        f"{len(report['lifted_certificates'])} lifted certificates."
    )


if __name__ == "__main__":
    main()

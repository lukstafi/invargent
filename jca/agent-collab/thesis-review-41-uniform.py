"""Executable direct arithmetic check and piecewise-selection checks for Review 41.

Checks the quantified uniform-bound criterion from Review 41 §uniform:
    Bad_t(x) := X(x) ∧ (∃ r. G(x, r)) ∧ ¬∃ k_1..k_t. C_t(x, k_1..k_t),
    C_t(x, k_1..k_t) := (⋀_j A(x, k_j)) ∧ ¬∃ r. (G(x, r) ∧ ⋀_j B(x, k_j, r)),
where B(x, k, r) = ∃ w. P(x, k, r, w) eliminates private witnesses separately
in each package. Keeps input coordinates x free so each test compares the full
failure region Bad_t(x) against an independently derived closed-form formula.

Also checks:
- Exact piecewise rational-affine selectors on rational open boxes (projection
  equivalence, per-piece admission and strict box membership, and pairwise
  disjointness on half-open domains matching `InvarGenT.Uniform.Select`).
- Symbolic relative openness of H_W = {x ∈ X | A_x ∩ W ≠ ∅} in X for open boxes
  W = (a, b), demonstrating why the finite subcover applies to shrinking fibres
  and fails at x = 0 in the reciprocal-input jump example.
- Negative controls for witness sharing, omitted empty-guard premise,
  result-dependent keys, weakened strict faces, overlapping closed endpoints,
  integer-sorted keys, and the base `finite_cover` vs. direct check at x = 1/4.
"""

from pathlib import Path
import runpy

import z3

HERE = Path(__file__).resolve().parent


def eliminate(formula):
    """Exact quantifier elimination in linear real arithmetic (equivalent to Q)."""
    return z3.Tactic("qe")(formula).as_expr()


def verdict(*facts):
    """Check satisfiability with definite sat/unsat verdicts only."""
    solver = z3.Solver()
    solver.add(*facts)
    result = solver.check()
    assert result != z3.unknown, f"Z3 returned unknown: {solver.reason_unknown()}"
    return str(result)


def assert_equiv(actual, expected, label=""):
    """Assert two quantifier-free formulas agree at every valuation."""
    diff = verdict(actual != expected)
    assert diff == "unsat", f"{label}: formulas disagree (diff is {diff})"


def _as_list(xs):
    if xs is None:
        return []
    if isinstance(xs, (list, tuple)):
        return list(xs)
    return [xs]


def cert_formula(
    x_vars,
    r_vars,
    key_dim,
    witness_dim,
    guard,
    admit,
    package,
    t,
    *,
    share_witness=False,
):
    """Build (flat_keys, C_t(x, k_1..k_t)) with private witnesses eliminated per key."""
    if not isinstance(t, int) or t <= 0:
        raise ValueError(f"bound t must be a positive integer, got {t!r}")

    xs = _as_list(x_vars)
    rs = _as_list(r_vars)
    key_tuples = [
        [z3.FreshReal(f"k_{j}_{c}") for c in range(key_dim)]
        for j in range(t)
    ]

    if share_witness:
        # Deliberately buggy variant (negative control): shares one witness tuple
        # across all t keys instead of eliminating w separately in each package.
        ws = [z3.FreshReal(f"w_shared_{c}") for c in range(witness_dim)]
        survives_all = z3.And(*(package(xs, kt, rs, ws) for kt in key_tuples))
        if ws:
            survives_all = eliminate(z3.Exists(ws, survives_all))
    else:
        projected_pkgs = []
        for j, kt in enumerate(key_tuples):
            ws = [z3.FreshReal(f"w_{j}_{c}") for c in range(witness_dim)]
            body = package(xs, kt, rs, ws)
            if ws:
                body = eliminate(z3.Exists(ws, body))
            projected_pkgs.append(body)
        survives_all = z3.And(*projected_pkgs)

    admitted_all = z3.And(*(admit(xs, kt) for kt in key_tuples))
    survives = eliminate(z3.Exists(rs, z3.And(guard(xs, rs), survives_all)))
    cert_t = z3.And(admitted_all, z3.Not(survives))
    flat_keys = [v for kt in key_tuples for v in kt]
    return flat_keys, cert_t, survives_all, admitted_all


def bad_region(
    x_vars,
    r_vars,
    key_dim,
    witness_dim,
    input_domain,
    guard,
    admit,
    package,
    t,
    *,
    share_witness=False,
    require_live_guard=True,
    result_dependent_key=False,
):
    """Build the quantifier-free failure region Bad_t(x) for positive bound t.

    Parameters
    ----------
    x_vars, r_vars : z3 Real variable or sequence of Real variables.
    key_dim : int >= 1, dimension of one key tuple.
    witness_dim : int >= 0, dimension of private witnesses per package.
    input_domain : callable(x_list) -> z3 BoolRef (the legal input domain X).
    guard : callable(x_list, r_list) -> z3 BoolRef (joint guard G).
    admit : callable(x_list, k_list) -> z3 BoolRef (admission relation A).
    package : callable(x_list, k_list, r_list, w_list) -> z3 BoolRef (package P).
    t : int >= 1, number of simultaneous keys per input.
    """
    xs = _as_list(x_vars)
    rs = _as_list(r_vars)
    flat_keys, cert_t, survives_all, admitted_all = cert_formula(
        xs, r_vars, key_dim, witness_dim, guard, admit, package, t,
        share_witness=share_witness,
    )

    if result_dependent_key:
        # Deliberately buggy variant (negative control): allows keys to depend on r.
        covered_r = eliminate(z3.Exists(flat_keys, z3.And(admitted_all, z3.Not(survives_all))))
        no_cover = eliminate(z3.Exists(rs, z3.And(guard(xs, rs), z3.Not(covered_r))))
    else:
        has_cert = eliminate(z3.Exists(flat_keys, cert_t))
        no_cover = z3.Not(has_cert)

    clauses = [input_domain(xs), no_cover]
    if require_live_guard:
        r_live = [z3.FreshReal(f"r_live_{c}") for c in range(len(rs))]
        clauses.append(eliminate(z3.Exists(r_live, guard(xs, r_live))))
    return z3.And(*clauses)


def check_fixed_input_bound(
    x_vals,
    r_vars,
    key_dim,
    witness_dim,
    guard,
    admit,
    package,
    t,
):
    """Decide whether a fixed rational input `x_vals` has a t-key certificate without QE over keys."""
    x_list = _as_list(x_vals)
    rs = _as_list(r_vars)
    if verdict(guard(x_list, rs)) == "unsat":
        return True
    _, cert_t, _, _ = cert_formula(
        x_list, rs, key_dim, witness_dim, guard, admit, package, t
    )
    return verdict(cert_t) == "sat"


def check_uniform_bound(
    x_vars,
    r_vars,
    key_dim,
    witness_dim,
    input_domain,
    guard,
    admit,
    package,
    t,
    **kwargs,
):
    """Return (passed, counterexample_dict_or_None) for direct arithmetic check Phi_t."""
    xs = _as_list(x_vars)
    bad = bad_region(
        xs, r_vars, key_dim, witness_dim, input_domain, guard, admit, package, t, **kwargs
    )
    solver = z3.Solver()
    solver.add(bad)
    result = solver.check()
    assert result != z3.unknown, f"Z3 returned unknown: {solver.reason_unknown()}"
    if result == z3.unsat:
        return True, None
    model = solver.model()
    ce = {v: model.eval(v, model_completion=True) for v in xs}
    # Independently re-verify that the extracted counterexample input satisfies Bad_t.
    subs = list(ce.items())
    assert verdict(z3.substitute(bad, *subs)) == "sat", (
        f"extracted counterexample {ce} failed re-verification"
    )
    return False, ce


def find_uniform_bound(
    x_vars,
    r_vars,
    key_dim,
    witness_dim,
    input_domain,
    guard,
    admit,
    package,
    max_t,
):
    """Increment t from 1 up to max_t until Phi_t succeeds, returning t or None."""
    for t in range(1, max_t + 1):
        ok, _ = check_uniform_bound(
            x_vars, r_vars, key_dim, witness_dim, input_domain, guard, admit, package, t
        )
        if ok:
            return t
    return None


def _uninterpreted_consts(expr):
    """Collect uninterpreted 0-ary Z3 constants appearing in `expr`."""
    seen = set()
    consts = {}

    def walk(node):
        nid = node.get_id()
        if nid in seen:
            return
        seen.add(nid)
        if z3.is_const(node) and node.decl().kind() == z3.Z3_OP_UNINTERPRETED:
            consts[nid] = node
            return
        for child in node.children():
            walk(child)

    walk(expr)
    return consts


def _rational_affine_status(expr, allowed_ids):
    """Return `(is_affine, is_constant)` for a Z3 arithmetic expression over `allowed_ids`."""
    if z3.is_rational_value(expr) or z3.is_int_value(expr):
        return True, True
    if z3.is_const(expr) and expr.decl().kind() == z3.Z3_OP_UNINTERPRETED:
        return (expr.get_id() in allowed_ids), False
    kind = expr.decl().kind()
    children = expr.children()
    if kind in (z3.Z3_OP_ADD, z3.Z3_OP_SUB, z3.Z3_OP_UMINUS):
        statuses = [_rational_affine_status(c, allowed_ids) for c in children]
        return all(aff for aff, _ in statuses), all(cst for _, cst in statuses)
    if kind == z3.Z3_OP_MUL:
        statuses = [_rational_affine_status(c, allowed_ids) for c in children]
        if not all(aff for aff, _ in statuses):
            return False, False
        non_const = sum(1 for _, cst in statuses if not cst)
        return non_const <= 1, non_const == 0
    if kind == z3.Z3_OP_DIV and len(children) == 2:
        num_aff, num_cst = _rational_affine_status(children[0], allowed_ids)
        den_aff, den_cst = _rational_affine_status(children[1], allowed_ids)
        if not (num_aff and den_aff and den_cst):
            return False, False
        if verdict(children[1] == 0) != "unsat":
            return False, False
        return True, num_cst
    return False, False


class PieceVerificationError(ValueError):
    """Raised by `verify_pieces` when supplied selector pieces violate a contract.

    Kept distinct from `AssertionError` so solver `unknown` verdicts from
    `verdict(...)` propagate instead of being caught by negative controls.
    """


def verify_pieces(x_vars, k_vars, relation, pieces, *, expected_projection=None, label=""):
    """Independently verify input-only piecewise rational-affine selectors in Z3.

    Checks:
    1. Every piece domain and selector expression mentions only the declared
       input coordinates `x_vars`, and every selector expression is rational-affine.
    2. Union of piece domains equals the existential projection `∃ k. relation(x, k)`
       (and matches `expected_projection` when supplied).
    3. On every piece `(domain, key_exprs)`, `domain(x) -> relation(x, key_exprs(x))`.
    4. Distinct piece domains are pairwise disjoint.
    """
    xs = _as_list(x_vars)
    ks = _as_list(k_vars)
    allowed_ids = {v.get_id() for v in xs}
    proj = eliminate(z3.Exists(ks, relation))
    union_dom = z3.Or(*(dom for dom, _ in pieces)) if pieces else z3.BoolVal(False)
    if verdict(union_dom != proj) != "unsat":
        raise PieceVerificationError(f"{label}: union vs projection mismatch")
    if expected_projection is not None and verdict(proj != expected_projection) != "unsat":
        raise PieceVerificationError(f"{label}: projection vs expected mismatch")
    for idx, (dom, exprs) in enumerate(pieces):
        dom_extra = set(_uninterpreted_consts(dom).keys()) - allowed_ids
        if dom_extra:
            raise PieceVerificationError(f"{label} piece {idx}: domain uses non-input variables")
        expr_list = _as_list(exprs)
        if len(expr_list) != len(ks):
            raise PieceVerificationError(f"{label} piece {idx}: key arity mismatch")
        for c_idx, expr in enumerate(expr_list):
            expr_extra = set(_uninterpreted_consts(expr).keys()) - allowed_ids
            if expr_extra:
                raise PieceVerificationError(
                    f"{label} piece {idx} coord {c_idx}: expression uses non-input variables"
                )
            is_aff, _ = _rational_affine_status(expr, allowed_ids)
            if not is_aff:
                raise PieceVerificationError(
                    f"{label} piece {idx} coord {c_idx}: expression {expr} is not rational-affine"
                )
        substituted = z3.substitute(relation, *zip(ks, expr_list))
        if verdict(dom, z3.Not(substituted)) != "unsat":
            raise PieceVerificationError(f"{label} piece {idx}: soundness failed")
    for i in range(len(pieces)):
        for j in range(i + 1, len(pieces)):
            if verdict(pieces[i][0], pieces[j][0]) != "unsat":
                raise PieceVerificationError(f"{label} pieces {i} and {j}: domains overlap")


def check_relative_openness_1d(x_var, k_vars, input_domain, admit, box_bounds=None):
    """Check whether H_W = {x ∈ X | A_x ∩ W ≠ ∅} is relatively open in X.

    If `box_bounds` is None, universally quantifies over all open boxes W = ∏ (a_i, b_i)
    with a_i < b_i; otherwise checks the specific box `box_bounds = [(lo_i, hi_i), ...]`.
    Returns (is_open, witness_or_None).
    """
    ks = _as_list(k_vars)
    d = len(ks)
    x0 = z3.FreshReal("open_x0")
    x1 = z3.FreshReal("open_x1")
    eps = z3.FreshReal("open_eps")

    if box_bounds is None:
        lo_vars = [z3.FreshReal(f"box_lo_{c}") for c in range(d)]
        hi_vars = [z3.FreshReal(f"box_hi_{c}") for c in range(d)]
        box_ok = z3.And(*(lo_vars[c] < hi_vars[c] for c in range(d)))
    else:
        lo_vars = [lo for lo, _ in box_bounds]
        hi_vars = [hi for _, hi in box_bounds]
        box_ok = z3.BoolVal(True)

    def hit_at(xv):
        k_fresh = [z3.FreshReal(f"khit_{c}") for c in range(d)]
        in_box = z3.And(*(z3.And(lo_vars[c] < k_fresh[c], k_fresh[c] < hi_vars[c]) for c in range(d)))
        return eliminate(z3.Exists(k_fresh, z3.And(admit(xv, k_fresh), in_box)))

    hit0 = hit_at(x0)
    hit1 = hit_at(x1)
    # Relative openness at x0: ∃ eps > 0. ∀ x1. (X(x1) ∧ |x1 - x0| < eps) -> H_W(x1)
    bad_near = eliminate(
        z3.Exists([x1], z3.And(input_domain(x1), x0 - eps < x1, x1 < x0 + eps, z3.Not(hit1)))
    )
    has_ball = eliminate(z3.Exists([eps], z3.And(eps > 0, z3.Not(bad_near))))
    # Counterexample to openness: valid box, x0 ∈ X ∩ H_W, and no relative open ball around x0.
    failure = z3.And(box_ok, input_domain(x0), hit0, z3.Not(has_ball))
    solver = z3.Solver()
    solver.add(failure)
    result = solver.check()
    assert result != z3.unknown, f"Z3 returned unknown: {solver.reason_unknown()}"
    if result == z3.unsat:
        return True, None
    model = solver.model()
    return False, model.eval(x0, model_completion=True)


# ---------------------------------------------------------------------------
# Case 1: Strict and weak endpoints, one-sided bounds, unbounded, solved eq
# ---------------------------------------------------------------------------

def test_endpoints():
    x, k, r = z3.Reals("x k r")

    # 1a. Strict-endpoint line A_x = {x} (k = x) on W = (0, 1) and W' = (-1, 2).
    rel_open = z3.And(0 <= x, x <= 1, x <= k, k <= x, 0 < k, k < 1)
    verify_pieces(
        x, k, rel_open,
        [(z3.And(0 < x, x < 1), x)],
        expected_projection=z3.And(0 < x, x < 1),
        label="strict-endpoint line on (0,1)",
    )
    # Endpoints x = 0 and x = 1 are excluded on (0, 1) and restored on (-1, 2).
    assert verdict(z3.And(0 < x, x < 1), z3.Or(x == 0, x == 1)) == "unsat"
    rel_wide = z3.And(0 <= x, x <= 1, x <= k, k <= x, -1 < k, k < 2)
    verify_pieces(
        x, k, rel_wide,
        [(z3.And(0 <= x, x <= 1), x)],
        expected_projection=z3.And(0 <= x, x <= 1),
        label="strict-endpoint line on (-1,2)",
    )

    # 1b. Tied weak and strict bounds: 0 <= k, 0 < k, k <= x, k < 1 on [0, 2].
    # At x = 0 the strict lower bound 0 < k eliminates the singleton k = 0.
    rel_tied = z3.And(0 <= x, x <= 2, 0 <= k, 0 < k, k <= x, k < 1)
    verify_pieces(
        x, k, rel_tied,
        [
            (z3.And(0 < x, x <= 1), x / 2),
            (z3.And(1 < x, x <= 2), z3.Q(1, 2)),
        ],
        expected_projection=z3.And(0 < x, x <= 2),
        label="tied weak/strict lower bounds",
    )

    # 1c. One-sided bounds (lower-only L+1, upper-only U-1) and unbounded (0).
    verify_pieces(
        x, k, z3.And(x <= k, 0 < k),
        [
            (x < 0, z3.RealVal(1)),
            (0 <= x, x + 1),
        ],
        expected_projection=z3.BoolVal(True),
        label="lower-only reconstruction L+1",
    )
    verify_pieces(
        x, k, z3.And(k <= x, k < 1),
        [
            (x <= 1, x - 1),
            (1 < x, z3.RealVal(0)),
        ],
        expected_projection=z3.BoolVal(True),
        label="upper-only reconstruction U-1",
    )
    verify_pieces(
        x, k, z3.And(0 <= x, x <= 1),
        [(z3.And(0 <= x, x <= 1), z3.RealVal(0))],
        expected_projection=z3.And(0 <= x, x <= 1),
        label="unbounded key reconstruction 0",
    )

    # 1d. Open-endpoint obstruction on closed guard [0, 1] vs. open guard (0, 1)
    # with refutation radius 1/2: one open interval (k - 1/2, k + 1/2) covers (0, 1)
    # at k = 1/2, but cannot cover both closed endpoints 0 and 1 simultaneously.
    pkg_half = lambda xs, ks, rs, ws: z3.Or(rs[0] + z3.Q(1, 2) <= ks[0], ks[0] + z3.Q(1, 2) <= rs[0])
    admit_unit = lambda xs, ks: z3.And(0 <= ks[0], ks[0] <= 1)
    dom_zero = lambda xs: xs[0] == 0

    bad1_closed = bad_region(
        x, r, 1, 0, dom_zero,
        lambda xs, rs: z3.And(0 <= rs[0], rs[0] <= 1),
        admit_unit, pkg_half, t=1,
    )
    assert_equiv(bad1_closed, x == 0, label="closed [0,1] radius 1/2 t=1")
    ok2_closed, _ = check_uniform_bound(
        x, r, 1, 0, dom_zero,
        lambda xs, rs: z3.And(0 <= rs[0], rs[0] <= 1),
        admit_unit, pkg_half, t=2,
    )
    assert ok2_closed

    ok1_open, _ = check_uniform_bound(
        x, r, 1, 0, dom_zero,
        lambda xs, rs: z3.And(0 < rs[0], rs[0] < 1),
        admit_unit, pkg_half, t=1,
    )
    assert ok1_open

    print("Case 1 (endpoints, ties, one-sided/unbounded, closed vs open endpoints): ok.", flush=True)


# ---------------------------------------------------------------------------
# Case 2: Shrinking fibres (lower hemicontinuity holds; finite subcover applies)
# ---------------------------------------------------------------------------

def test_shrinking_fibres():
    x, u, v, k, r = z3.Reals("x u v k r")

    # 2a. 2D shrinking fibre: 0 <= x <= 1, A_x = {(u, v) : 0 <= u <= x, v = 2u}.
    # On W = (-1, 2) x (0, 1), H_W = (0, 1] with disjoint half-open pieces matching
    # Select.lean's firstMinGuard tie-break (u <= x precedes projected 2u < 1):
    # (0, 1/2] -> (x/2, x) and (1/2, 1] -> (1/4, 1/2); x = 0 is excluded.
    admit_2d = lambda xv, ks: z3.And(0 <= xv, xv <= 1, 0 <= ks[0], ks[0] <= xv, ks[1] == 2 * ks[0])
    rel_2d_open = z3.And(admit_2d(x, [u, v]), -1 < u, u < 2, 0 < v, v < 1)
    verify_pieces(
        x, [u, v], rel_2d_open,
        [
            (z3.And(0 < x, x <= z3.Q(1, 2)), [x / 2, x]),
            (z3.And(z3.Q(1, 2) < x, x <= 1), [z3.Q(1, 4), z3.Q(1, 2)]),
        ],
        expected_projection=z3.And(0 < x, x <= 1),
        label="2D shrinking fibre on (-1,2)x(0,1)",
    )
    # Changing the second open interval to (-1, 1) restores the weak singleton (0, 0) at x = 0.
    rel_2d_wide = z3.And(admit_2d(x, [u, v]), -1 < u, u < 2, -1 < v, v < 1)
    verify_pieces(
        x, [u, v], rel_2d_wide,
        [
            (z3.And(0 <= x, x <= z3.Q(1, 2)), [x / 2, x]),
            (z3.And(z3.Q(1, 2) < x, x <= 1), [z3.Q(1, 4), z3.Q(1, 2)]),
        ],
        expected_projection=z3.And(0 <= x, x <= 1),
        label="2D shrinking fibre on (-1,2)x(-1,1)",
    )

    # Symbolic relative openness of H_W in X = [0, 1] for ALL 2D open boxes W = (a1,b1)x(a2,b2).
    is_open_2d, ce_2d = check_relative_openness_1d(
        x, [u, v], lambda xv: z3.And(0 <= xv, xv <= 1), admit_2d
    )
    assert is_open_2d, f"2D shrinking fibre should be lower hemicontinuous, got {ce_2d}"

    # 2b. Uniform shrinking family on that 2D admission: guard 0 <= r <= x,
    # refutation |r - u| < 1/2 (package: r + 1/2 <= u \/ u + 1/2 <= r).
    # Exact failure region: Bad_1(x) <-> (x == 1), and Bad_2(x) = empty (u = x/4, 3x/4).
    pkg_2d = lambda xs, ks, rs, ws: z3.Or(rs[0] + z3.Q(1, 2) <= ks[0], ks[0] + z3.Q(1, 2) <= rs[0])
    dom_unit = lambda xs: z3.And(0 <= xs[0], xs[0] <= 1)
    guard_tri = lambda xs, rs: z3.And(0 <= rs[0], rs[0] <= xs[0])
    admit_2d_list = lambda xs, ks: admit_2d(xs[0], ks)

    bad1_2d = bad_region(x, r, 2, 0, dom_unit, guard_tri, admit_2d_list, pkg_2d, t=1)
    assert_equiv(bad1_2d, x == 1, label="uniform shrinking family Bad_1")
    bad2_2d = bad_region(x, r, 2, 0, dom_unit, guard_tri, admit_2d_list, pkg_2d, t=2)
    assert_equiv(bad2_2d, z3.BoolVal(False), label="uniform shrinking family Bad_2")
    assert find_uniform_bound(x, r, 2, 0, dom_unit, guard_tri, admit_2d_list, pkg_2d, max_t=3) == 2

    # 2c. 1D radius-1/4 shrinking triangle: A_x = [0, x], G = {0 <= r <= x <= 1}, |r - k| < 1/4.
    # Open intervals of width 1/2 miss endpoints at t = 1 and t = 2; t = 3 succeeds.
    admit_tri = lambda xs, ks: z3.And(0 <= ks[0], ks[0] <= xs[0])
    pkg_qtr = lambda xs, ks, rs, ws: z3.Or(rs[0] + z3.Q(1, 4) <= ks[0], ks[0] + z3.Q(1, 4) <= rs[0])
    bad1_tri = bad_region(x, r, 1, 0, dom_unit, guard_tri, admit_tri, pkg_qtr, t=1)
    assert_equiv(bad1_tri, z3.And(z3.Q(1, 2) <= x, x <= 1), label="1D shrinking triangle Bad_1")
    bad2_tri = bad_region(x, r, 1, 0, dom_unit, guard_tri, admit_tri, pkg_qtr, t=2)
    assert_equiv(bad2_tri, x == 1, label="1D shrinking triangle Bad_2")
    assert find_uniform_bound(x, r, 1, 0, dom_unit, guard_tri, admit_tri, pkg_qtr, max_t=4) == 3

    # 2d. 1D moving cone A_x = [x, 2x] on W = (1/2, 3/2): H_W = (1/4, 1].
    # No constant key works on [0, 1], and Select.lean's midpoint algorithm partitions
    # (1/4, 1] into 3 disjoint pieces matching firstMaxGuard (x before 1/2) and
    # firstMinGuard (2x before 3/2): (1/4, 1/2), [1/2, 3/4], (3/4, 1].
    rel_cone = z3.And(0 <= x, x <= 1, x <= k, k <= 2 * x, z3.Q(1, 2) < k, k < z3.Q(3, 2))
    verify_pieces(
        x, k, rel_cone,
        [
            (z3.And(z3.Q(1, 4) < x, x < z3.Q(1, 2)), x + z3.Q(1, 4)),
            (z3.And(z3.Q(1, 2) <= x, x <= z3.Q(3, 4)), z3.Q(3, 2) * x),
            (z3.And(z3.Q(3, 4) < x, x <= 1), x / 2 + z3.Q(3, 4)),
        ],
        expected_projection=z3.And(z3.Q(1, 4) < x, x <= 1),
        label="1D moving cone on (1/2, 3/2)",
    )
    is_open_cone, ce_cone = check_relative_openness_1d(
        x, k, lambda xv: z3.And(0 <= xv, xv <= 1),
        lambda xv, ks: z3.And(0 <= xv, xv <= 1, xv <= ks[0], ks[0] <= 2 * xv),
    )
    assert is_open_cone, f"1D moving cone should be lower hemicontinuous, got {ce_cone}"

    # 2e. Genuine single-affine obstruction on one convex cell and one open box:
    # on [0, 1]^2, max(0, x + y - 1) <= k <= min(x, y) inside W = (-1, 2) forces
    # k(0,0) = k(1,0) = k(0,1) = 0 and k(1,1) = 1, ruling out any single affine selector
    # a*x + b*y + c while 2 disjoint piecewise rational-affine pieces cover [0, 1]^2.
    y, ca, cb, cc = z3.Reals("y ca cb cc")
    rel_square = z3.And(
        0 <= x, x <= 1, 0 <= y, y <= 1,
        0 <= k, x + y - 1 <= k, k <= x, k <= y,
        -1 < k, k < 2,
    )
    verify_pieces(
        [x, y], k, rel_square,
        [
            (z3.And(0 <= x, x <= 1, 0 <= y, y <= 1, x + y <= 1), z3.RealVal(0)),
            (z3.And(0 <= x, x <= 1, 0 <= y, y <= 1, 1 < x + y), x + y - 1),
        ],
        expected_projection=z3.And(0 <= x, x <= 1, 0 <= y, y <= 1),
        label="4-corner convex cell on (-1, 2)",
    )
    # Verify no single affine selector ca*x + cb*y + cc works on the 4 corners.
    single_aff = z3.And(
        *(z3.substitute(rel_square, (x, z3.RealVal(cx)), (y, z3.RealVal(cy)),
                        (k, ca * cx + cb * cy + cc))
          for cx, cy in ((0, 0), (1, 0), (0, 1), (1, 1)))
    )
    assert verdict(single_aff) == "unsat", "4-corner cell must admit no single affine selector"

    print("Case 2 (2D shrinking fibre, uniform family, 1D triangle, 1D moving cone, l.h.c.): ok.",
          flush=True)


# ---------------------------------------------------------------------------
# Case 3: Review 41 reciprocal-input jump example (uniformity fails)
# ---------------------------------------------------------------------------

def jump_components():
    dom = lambda xs: z3.And(0 <= xs[0], xs[0] <= 1)
    guard = lambda xs, rs: z3.And(0 <= rs[0], rs[0] <= 1)
    admit = lambda xs, ks: z3.Or(
        z3.And(0 <= ks[0], ks[0] <= 1),
        z3.And(xs[0] == 0, ks[0] == 3),
    )
    package = lambda xs, ks, rs, ws: z3.And(
        -1 <= rs[0],
        rs[0] <= 1,
        z3.Or(rs[0] == -1, 0 <= rs[0]),
        z3.Or(rs[0] + xs[0] <= ks[0], ks[0] + xs[0] <= rs[0]),
        z3.Or(ks[0] <= 1, rs[0] <= -1),
    )
    return dom, guard, admit, package


def test_reciprocal_jump():
    x, k, r = z3.Reals("x k r")
    dom, guard, admit, package = jump_components()

    # 3a. Pointwise exclusion Psi holds everywhere on G = [0, 1] x [0, 1].
    has_ref = eliminate(
        z3.Exists([k], z3.And(admit([x], [k]), z3.Not(package([x], [k], [r], []))))
    )
    assert verdict(dom([x]), guard([x], [r]), z3.Not(has_ref)) == "unsat"

    # 3b. Failure of lower hemicontinuity at x = 0 around isolated extra key k = 3:
    # H_(2, 4) = {0} is not relatively open in X = [0, 1].
    rel_extra = z3.And(dom([x]), admit([x], [k]), 2 < k, k < 4)
    verify_pieces(
        x, k, rel_extra,
        [(x == 0, z3.RealVal(3))],
        expected_projection=(x == 0),
        label="jump extra-key box (2, 4)",
    )
    is_open_jump, ce_x = check_relative_openness_1d(
        x, k, lambda xv: z3.And(0 <= xv, xv <= 1),
        lambda xv, ks: admit([xv], ks),
        box_bounds=[(z3.RealVal(2), z3.RealVal(4))],
    )
    assert not is_open_jump and ce_x == 0, f"expected openness failure at x = 0, got {ce_x}"

    # 3c. Exact failure region Bad_t(x) <-> (0 < x <= 1/(2t)) for t = 1, 2, 3.
    for t in (1, 2, 3):
        bad_t = bad_region(x, r, 1, 0, dom, guard, admit, package, t=t)
        expected_t = z3.And(0 < x, x <= z3.Q(1, 2 * t))
        assert_equiv(bad_t, expected_t, label=f"jump Bad_{t}")
        solver = z3.Solver()
        solver.add(bad_t)
        assert solver.check() == z3.sat
        ce_val = solver.model().eval(x, model_completion=True)
        assert verdict(z3.substitute(bad_t, (x, ce_val))) == "sat"

    # 3d. Direct fixed-input check at x = 1/(2t) for t = 4, 5, 6 (using SAT on C_t
    # directly over the t + 1 marks 0, 1/t, ..., 1 without QE over keys, plus verifying
    # that t + 1 midpoints (2u+1)/(2(t+1)) refute the entire interval [0, 1]).
    for t in (4, 5, 6):
        x_val = z3.Q(1, 2 * t)
        marks_guard = lambda xs, rs, t=t: z3.Or(*(rs[0] == z3.Q(j, t) for j in range(t + 1)))
        assert not check_fixed_input_bound(x_val, r, 1, 0, marks_guard, admit, package, t=t), (
            f"jump at x=1/(2*{t}) should fail for t={t} on the {t+1} marks"
        )
        mids = [z3.Q(2 * u + 1, 2 * (t + 1)) for u in range(t + 1)]
        assert verdict(
            x == x_val,
            guard([x], [r]),
            *(package([x], [m], [r], []) for m in mids),
        ) == "unsat"

    # 3e. Restricted jump on X = {0} U [1/3, 1]: x = 0 is now relatively isolated,
    # so H_W is relatively open in X, finite subcover applies, Bad_1 = [1/3, 1/2], Bad_2 = empty.
    dom_iso = lambda xs: z3.Or(xs[0] == 0, z3.And(z3.Q(1, 3) <= xs[0], xs[0] <= 1))
    is_open_iso, ce_iso = check_relative_openness_1d(
        x, k, lambda xv: dom_iso([xv]),
        lambda xv, ks: admit([xv], ks),
    )
    assert is_open_iso, f"restricted jump on {{0}} U [1/3, 1] should be l.h.c., got {ce_iso}"
    bad1_iso = bad_region(x, r, 1, 0, dom_iso, guard, admit, package, t=1)
    assert_equiv(bad1_iso, z3.And(z3.Q(1, 3) <= x, x <= z3.Q(1, 2)), label="restricted jump Bad_1")
    bad2_iso = bad_region(x, r, 1, 0, dom_iso, guard, admit, package, t=2)
    assert_equiv(bad2_iso, z3.BoolVal(False), label="restricted jump Bad_2")

    # 3f. Restricted jump on [eps, 1] for eps in {1, 1/2, 1/3, 1/4}: sharp threshold floor(n/2)+1.
    for n in (1, 2, 3, 4):
        dom_eps = lambda xs, n=n: z3.And(z3.Q(1, n) <= xs[0], xs[0] <= 1)
        expected_t = n // 2 + 1
        found = find_uniform_bound(x, r, 1, 0, dom_eps, guard, admit, package, max_t=expected_t)
        assert found == expected_t, f"on [1/{n}, 1], expected t={expected_t}, got {found}"

    # 3g. Finite native observations r in {0, 1} on unrestricted jump:
    # Bad_1(x) <-> (0 < x <= 1/2), and Bad_2 = empty (no continuity needed!).
    guard_int = lambda xs, rs: z3.Or(rs[0] == 0, rs[0] == 1)
    bad1_int = bad_region(x, r, 1, 0, dom, guard_int, admit, package, t=1)
    assert_equiv(bad1_int, z3.And(0 < x, x <= z3.Q(1, 2)), label="finite observations Bad_1")
    bad2_int = bad_region(x, r, 1, 0, dom, guard_int, admit, package, t=2)
    assert_equiv(bad2_int, z3.BoolVal(False), label="finite observations Bad_2")

    print("Case 3 (reciprocal jump, l.h.c. failure, exact Bad_t, restricted jump, finite obs): ok.",
          flush=True)


# ---------------------------------------------------------------------------
# Case 4: Quantifier, base-vs-direct, and negative controls
# ---------------------------------------------------------------------------

def test_controls():
    x, u, v, k, r = z3.Reals("x u v k r")
    dom, guard, admit, package = jump_components()

    # 4a. Empty guard + empty admission passes vacuously; live guard + empty admission fails.
    empty_admit = lambda xs, ks: z3.BoolVal(False)
    empty_guard = lambda xs, rs: z3.BoolVal(False)
    live_guard = lambda xs, rs: rs[0] == 0
    triv_pkg = lambda xs, ks, rs, ws: z3.BoolVal(True)
    dom_unit = lambda xs: z3.And(0 <= xs[0], xs[0] <= 1)

    ok_vac, _ = check_uniform_bound(x, r, 1, 0, dom_unit, empty_guard, empty_admit, triv_pkg, t=1)
    assert ok_vac, "empty guard with empty admission should succeed vacuously"
    ok_live, _ = check_uniform_bound(x, r, 1, 0, dom_unit, live_guard, empty_admit, triv_pkg, t=1)
    assert not ok_live, "live guard with empty admission must fail"

    # 4b. Negative control: dropping empty-guard premise falsely rejects when A_x is empty
    # on inputs where G_x is empty.
    half_admit = lambda xs, ks: z3.And(z3.Q(1, 2) <= xs[0], ks[0] == 0)
    half_guard = lambda xs, rs: z3.And(z3.Q(1, 2) <= xs[0], rs[0] == 0)
    false_pkg = lambda xs, ks, rs, ws: z3.BoolVal(False)
    ok_with_live, _ = check_uniform_bound(
        x, r, 1, 0, dom_unit, half_guard, half_admit, false_pkg, t=1, require_live_guard=True
    )
    ok_without_live, ce_empty = check_uniform_bound(
        x, r, 1, 0, dom_unit, half_guard, half_admit, false_pkg, t=1, require_live_guard=False
    )
    assert ok_with_live and not ok_without_live and ce_empty is not None

    # 4c. Private-witness checks:
    # (i) Positive multi-key check with genuine witness projection:
    #     P(x, k, r, w) := 0 <= w <= 1/4 /\ (r + 1/2 <= k + w \/ k + 1/2 <= r + w),
    #     which projects to (r + 1/4 <= k \/ k + 1/4 <= r) on the 1D shrinking triangle.
    admit_tri = lambda xs, ks: z3.And(0 <= ks[0], ks[0] <= xs[0])
    guard_tri = lambda xs, rs: z3.And(0 <= rs[0], rs[0] <= xs[0])
    pkg_tri_wit = lambda xs, ks, rs, ws: z3.And(
        0 <= ws[0], ws[0] <= z3.Q(1, 4),
        z3.Or(rs[0] + z3.Q(1, 2) <= ks[0] + ws[0], ks[0] + z3.Q(1, 2) <= rs[0] + ws[0]),
    )
    bad2_wit = bad_region(x, r, 1, 1, dom_unit, guard_tri, admit_tri, pkg_tri_wit, t=2)
    assert_equiv(bad2_wit, x == 1, label="positive witness projection Bad_2")
    bad3_wit = bad_region(x, r, 1, 1, dom_unit, guard_tri, admit_tri, pkg_tri_wit, t=3)
    assert_equiv(bad3_wit, z3.BoolVal(False), label="positive witness projection Bad_3")

    # (ii) Negative control: witness-sharing bug on P(k, w) := (w = k).
    # With separate witness elimination per key, ∃w. w = k is always True, so Bad_2 = X.
    # Sharing one w across k_1, k_2 makes ∃w. (w = k_1 ∧ w = k_2) False whenever k_1 ≠ k_2!
    pkg_wit = lambda xs, ks, rs, ws: ws[0] == ks[0]
    admit_any = lambda xs, ks: z3.BoolVal(True)
    bad_sep = bad_region(
        x, r, 1, 1, dom_unit, live_guard, admit_any, pkg_wit, t=2, share_witness=False
    )
    bad_shared = bad_region(
        x, r, 1, 1, dom_unit, live_guard, admit_any, pkg_wit, t=2, share_witness=True
    )
    assert_equiv(bad_sep, z3.And(0 <= x, x <= 1), label="separate witness Bad_2")
    assert_equiv(bad_shared, z3.BoolVal(False), label="buggy shared witness falsely passes")

    # 4d. Negative control: allowing result-dependent keys falsely passes t = 1 at x = 1/2.
    dom_half = lambda xs: xs[0] == z3.Q(1, 2)
    ok_input_only, _ = check_uniform_bound(
        x, r, 1, 0, dom_half, guard, admit, package, t=1, result_dependent_key=False
    )
    ok_result_dep, _ = check_uniform_bound(
        x, r, 1, 0, dom_half, guard, admit, package, t=1, result_dependent_key=True
    )
    assert not ok_input_only and ok_result_dep

    # 4e. Negative control: weakening strict face x > 0 to x >= 0 on 2D shrinking fibre fails Z3.
    admit_2d = lambda xv, ks: z3.And(0 <= xv, xv <= 1, 0 <= ks[0], ks[0] <= xv, ks[1] == 2 * ks[0])
    rel_2d_open = z3.And(admit_2d(x, [u, v]), -1 < u, u < 2, 0 < v, v < 1)
    try:
        verify_pieces(
            x, [u, v], rel_2d_open,
            [
                (z3.And(0 <= x, x <= z3.Q(1, 2)), [x / 2, x]),
                (z3.And(z3.Q(1, 2) < x, x <= 1), [z3.Q(1, 4), z3.Q(1, 2)]),
            ],
            label="weakened strict face control",
        )
        raise AssertionError("weakening strict face x > 0 to x >= 0 must fail verify_pieces")
    except PieceVerificationError as exc:
        assert "union vs projection" in str(exc), str(exc)

    # 4f. Negative control: overlapping closed endpoints at x = 1/2 fail disjointness check.
    try:
        verify_pieces(
            x, [u, v], rel_2d_open,
            [
                (z3.And(0 < x, x <= z3.Q(1, 2)), [x / 2, x]),
                (z3.And(z3.Q(1, 2) <= x, x <= 1), [z3.Q(1, 4), z3.Q(1, 2)]),
            ],
            label="overlapping endpoint control",
        )
        raise AssertionError("overlapping closed endpoints must fail verify_pieces")
    except PieceVerificationError as exc:
        assert "domains overlap" in str(exc), str(exc)

    # 4f2. Negative controls on verify_pieces class enforcement:
    # (i) Domain mentioning an undeclared result variable r must be rejected.
    try:
        verify_pieces(
            x, k, z3.And(0 < x, x < 1, 0 < k, k < 1),
            [
                (z3.And(0 < x, x < 1, r <= 0), z3.Q(1, 4)),
                (z3.And(0 < x, x < 1, 0 < r), z3.Q(3, 4)),
            ],
            label="non-input domain variable control",
        )
        raise AssertionError("domain mentioning non-input variable must fail verify_pieces")
    except PieceVerificationError as exc:
        assert "domain uses non-input variables" in str(exc), str(exc)

    # (ii) Nonlinear selector x * x on (0, 1) must be rejected.
    try:
        verify_pieces(
            x, k, z3.And(0 < x, x < 1, 0 < k, k < 1),
            [(z3.And(0 < x, x < 1), x * x)],
            label="nonlinear selector control",
        )
        raise AssertionError("nonlinear selector x*x must fail verify_pieces")
    except PieceVerificationError as exc:
        assert "not rational-affine" in str(exc), str(exc)

    # 4f3. Negative control: input variable named like an internal key prefix (`__k_0_0`)
    # must never be captured by generated quantifier variables.
    x_collide = z3.Real("__k_0_0")
    ok_collide, ce_collide = check_uniform_bound(
        x_collide, r, 1, 0,
        lambda xs: xs[0] == 1,
        lambda xs, rs: rs[0] == 0,
        lambda xs, ks: ks[0] == 0,
        lambda xs, ks, rs, ws: xs[0] == 1,
        t=1,
    )
    assert not ok_collide and ce_collide[x_collide] == 1, (
        f"input __k_0_0 must not be captured by key quantifier, got ok={ok_collide}, ce={ce_collide}"
    )

    # 4g. Negative control: integer unsatisfiability vs. rational feasibility at 5/2 on 4 < 2k < 6
    # (Lean's `Cover.odd_width_no_int_midpoint` independently proves `selectOpenBox` returns `5/2`).
    k_int = z3.Int("k_int")
    assert verdict(4 < 2 * k_int, 2 * k_int < 6) == "unsat"
    assert verdict(4 < 2 * k, 2 * k < 6, k == z3.Q(5, 2)) == "sat"

    # 4h. Base-vs-direct control at x = 1/4: base `thesis-review-41.py`'s `finite_cover`
    # bisection uses exactly 4 keys, while direct arithmetic check proves 3 suffice (and 2 fail).
    base_ns = runpy.run_path(str(HERE / "thesis-review-41.py"))
    bk, bl = base_ns["k"], base_ns["l"]
    bx = z3.Q(1, 4)
    base_admit = z3.Or(z3.And(0 <= bk, bk <= 1), z3.And(bx == 0, bk == 3))
    base_body = z3.And(
        -1 <= bl, bl <= 1, z3.Or(bl == -1, bl >= 0),
        z3.Or(bl + bx <= bk, bk + bx <= bl), z3.Or(bk <= 1, bl <= -1),
    )
    base_guard = z3.And(bl >= 0, bl <= 1)
    bisected = base_ns["finite_cover"](base_guard, base_admit, base_body, 0, 1)
    assert bisected is not None and len(bisected) == 4, (
        f"expected base finite_cover to return 4 keys at x=1/4, got {len(bisected)}"
    )
    assert not check_fixed_input_bound(z3.Q(1, 4), r, 1, 0, guard, admit, package, t=2)
    assert check_fixed_input_bound(z3.Q(1, 4), r, 1, 0, guard, admit, package, t=3)

    # 4i. Reject nonpositive bounds loudly.
    bad_t_caught = False
    try:
        bad_region(x, r, 1, 0, dom_unit, empty_guard, empty_admit, triv_pkg, t=0)
    except ValueError:
        bad_t_caught = True
    assert bad_t_caught

    print("Case 4 (quantifier controls, negative controls, base 4 vs direct 3 at x=1/4): ok.",
          flush=True)


def main():
    test_endpoints()
    test_shrinking_fibres()
    test_reciprocal_jump()
    test_controls()
    print("All Review 41 uniform-selection and direct-arithmetic checks passed.", flush=True)


if __name__ == "__main__":
    main()

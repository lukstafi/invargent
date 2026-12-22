"""Independent exact-arithmetic and Z3 verification for Reviews 63 and 64.

Companion to `thesis-review-63-64-completion.md`. Keeps historical reviews
`thesis-review-62.*`, `thesis-review-63.*`, and `thesis-review-64.*` intact.
"""
from collections import deque
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
import replay_support
replay_support.require_python(__file__, (3, 10), "zip(strict=True) in thesis-review-62.py")
import z3

# Load thesis-review-64.py once and reuse its SIGNED and BASE namespaces so
# thesis-review-62.py is not executed multiple times.
M64 = runpy.run_path(str(HERE / "thesis-review-64.py"))
SIGNED = M64["SIGNED"]
BASE = M64["BASE"]

identity = BASE["identity"]
mv = BASE["mv"]
mm = BASE["mm"]
transpose = BASE["transpose"]
dot = BASE["dot"]
coordinates = BASE["coordinates"]
span = BASE["span"]
linear_solutions = BASE["linear_solutions"]
inverse = BASE["inverse"]
positive_definite = BASE["positive_definite"]
observable = BASE["observable"]
finite_orbit_subspace = BASE["finite_orbit_subspace"]
finite_orbit = BASE["finite_orbit"]
residue = BASE["residue"]


class CertificateError(ValueError):
    """Raised when an independently checked certificate fails a requirement."""


def zval(q):
    q = F(q)
    return z3.RealVal(f"{q.numerator}/{q.denominator}")


def is_odd_prime(p):
    if not isinstance(p, int) or isinstance(p, bool) or p < 3 or p % 2 == 0:
        return False
    return all(p % d != 0 for d in range(3, isqrt(p) + 1, 2))


def mat_pow(m, exp):
    n = len(m)
    acc = identity(n)
    base = m
    k = exp
    while k > 0:
        if k & 1:
            acc = mm(acc, base)
        base = mm(base, base)
        k >>= 1
    return acc


def apply_word(mats, word):
    """Apply generator indices in `word` sequentially: word=(e1, e2) -> M_{e2} M_{e1}."""
    n = len(mats[0])
    acc = identity(n)
    for idx in word:
        acc = mm(mats[idx], acc)
    return acc


def right_inverse_lift(b_rows, y_obs):
    """Find a raw rational vector x with B x = y_obs (always exists since B has full row rank)."""
    if not b_rows:
        return ()
    n = len(b_rows[0])
    sol = linear_solutions(b_rows, y_obs, n)
    assert sol is not None
    return sol[0]


# ---------------------------------------------------------------------------
# 1. Six-regime gain classification and Review 63 verification
# ---------------------------------------------------------------------------

def classify_gains(rates):
    """Classify a nonempty tuple of rational gains into six disjoint regimes."""
    rates = tuple(F(r) for r in rates)
    if not rates:
        raise ValueError("gain list must be nonempty")
    r_min = min(rates)
    r_max = max(rates)
    abs_max = max(abs(r) for r in rates)
    matches = []
    if r_min > 1:
        matches.append("strictly_expanding")
    if r_min == 1 and r_max == 1:
        matches.append("all_neutral")
    if r_min == 1 and r_max > 1:
        matches.append("mixed_neutral_expanding")
    if r_min < 1 and abs_max > 1 and r_min < 0:
        matches.append("mixed_sign_expanding")
    if r_min < 1 and abs_max > 1 and r_min >= 0:
        matches.append("nonneg_expanding_contracting")
    if r_min < 1 and abs_max <= 1:
        matches.append("nonexpanding_sub_unit")
    assert len(matches) == 1, (rates, matches)
    return matches[0]


def verify_rate_grid_exhaustiveness():
    """Verify the six-regime partition over all length 1..3 tuples against Review 63's actual dispatch."""
    grid = (F(-2), F(-1), F(-1, 2), F(0), F(1, 2), F(1), F(2))
    eye1 = identity(1)
    guard1 = [((F(1),), F(1))]
    counts = {}
    total = 0
    for length in (1, 2, 3):
        for rates in product(grid, repeat=length):
            regime = classify_gains(rates)
            counts[regime] = counts.get(regime, 0) + 1
            total += 1
            fields1 = [(eye1, r) for r in rates]
            # Exercise thesis-review-63.py:decide directly and check its regime-specific outcomes.
            neg_status = SIGNED["decide"](eye1, fields1, guard1, [((F(0),), F(-2))])[0]
            neg1_status = SIGNED["decide"](eye1, fields1, guard1, [((F(0),), F(-1))])[0]
            pos_status = SIGNED["decide"](eye1, fields1, guard1, [((F(0),), F(1))])[0]
            zero_status = SIGNED["decide"](eye1, fields1, guard1, [((F(0),), F(0))])[0]
            x2_pos_status = SIGNED["decide"](eye1, fields1, guard1, [((F(2),), F(1))])[0]
            if regime == "strictly_expanding":
                assert (neg_status, pos_status, x2_pos_status) == ("negative slack", "typable", "typable")
            elif regime == "all_neutral":
                assert (neg_status, neg1_status, pos_status) == ("neutral guard failure", "typable", "typable")
            elif regime == "mixed_neutral_expanding":
                assert (neg_status, pos_status, x2_pos_status) == ("negative slack", "typable", "typable")
            else:
                b1, maps1, rates1, fact1, _, _ = observable(eye1, fields1, guard1)
                _, rows = SIGNED["finite_domain"](b1, maps1, rates1, fact1)
                has_t_ge_0 = ((F(0),), F(1), F(0)) in rows
                has_t_le_0 = ((F(0),), F(-1), F(0)) in rows
                has_zero_slope = ((F(1),), F(0), F(1)) in rows
                if regime == "mixed_sign_expanding":
                    assert has_t_ge_0 and has_t_le_0 and has_zero_slope
                    assert (pos_status, zero_status) == ("outside greatest polyhedral domain", "typable")
                elif regime == "nonneg_expanding_contracting":
                    assert has_t_ge_0 and (not has_t_le_0) and has_zero_slope
                    assert (neg_status, pos_status, x2_pos_status) == (
                        "outside greatest polyhedral domain",
                        "typable",
                        "outside greatest polyhedral domain",
                    )
                else:
                    assert regime == "nonexpanding_sub_unit"
                    assert (not has_t_ge_0) and (not has_t_le_0)
                    assert has_zero_slope == (min(abs(r) for r in rates) < 1)
                    assert (neg1_status, pos_status) == ("typable", "typable")
    assert total == 7 + 49 + 343 == 399
    assert len(counts) == 6 and all(c > 0 for c in counts.values())
    return total, counts


def verify_finite_domain_inductive(basis, rows, maps, rates, guards):
    """Independently check in Z3 that (basis, rows) satisfies all guards and is inductive."""
    d = len(basis)
    ys = [z3.Real(f"u_{i}") for i in range(d)]
    t = z3.Real("t")
    lam = z3.Real("lam")

    def in_domain(u_vec, t_expr):
        clauses = [lam >= 0]
        for a, r, c in rows:
            lhs = sum(zval(coeff) * u for coeff, u in zip(a, u_vec))
            clauses.append(lhs <= zval(r) * t_expr + zval(c) * lam)
        return z3.And(*clauses)

    dom = in_domain(ys, t)

    # Check every written guard on the restricted coordinates y = sum_j u_j * basis[j].
    for a, c in guards:
        factored_a = tuple(dot(a, bvec) for bvec in basis)
        lhs = sum(zval(coeff) * u for coeff, u in zip(factored_a, ys))
        s = z3.SolverFor("QF_LRA")
        s.add(dom, z3.Not(lhs <= zval(c) * lam + t))
        res = s.check()
        if res == z3.unknown:
            raise AssertionError(f"Z3 returned unknown on guard check: {s.reason_unknown()}")
        if res != z3.unsat:
            raise CertificateError("finite-domain rows do not imply written guard")

    # Check one-step inductiveness under every field (M_e, r_e).
    for m, r in zip(maps, rates):
        # Verify basis spans an M_e-invariant subspace and compute restricted action.
        restricted_cols = []
        for bvec in basis:
            coords = coordinates(mv(m, bvec), basis)
            if coords is None:
                raise CertificateError("subspace L is not invariant under field matrix")
            restricted_cols.append(coords)
        restricted_m = transpose(tuple(restricted_cols)) if basis else ()
        next_u = [sum(zval(entry) * u for entry, u in zip(row, ys)) for row in restricted_m]
        next_t = zval(r) * t
        s = z3.SolverFor("QF_LRA")
        s.add(dom, z3.Not(in_domain(next_u, next_t)))
        res = s.check()
        if res == z3.unknown:
            raise AssertionError(f"Z3 returned unknown on inductiveness check: {s.reason_unknown()}")
        if res != z3.unsat:
            raise CertificateError("finite-domain rows are not inductive under field")


def verify_positive_word_reachability(actions, rates):
    """Verify every element of finite group J_full is a positive word and check contracting/reset witnesses."""
    if not actions or not actions[0]:
        return 1
    d = len(actions[0])
    unit = identity(d)
    # Enumerate positive-word semigroup and confirm it forms a group (contains every inverse).
    words = {unit: ()}
    todo = deque([unit])
    while todo:
        g = todo.popleft()
        w = words[g]
        for idx, m in enumerate(actions):
            h = mm(m, g)
            if h not in words:
                words[h] = (*w, idx)
                todo.append(h)
    for g, w in words.items():
        assert apply_word(actions, w) == g
        assert inverse(g) in words, "semigroup on L failed to contain group inverse"

    # For each generator with |r| < 1, verify positive-word reachability for every g in J_full.
    for idx, (m, r) in enumerate(zip(actions, rates)):
        if abs(r) >= 1:
            continue
        order = 1
        cur = m
        while cur != unit:
            cur = mm(m, cur)
            order += 1
        assert mat_pow(m, order) == unit
        if r == 0:
            # Reset: apply idx first, then positive word for g * m^(order - 1).
            inv_m = mat_pow(m, order - 1)
            for g in words:
                prefix_mat = mm(g, inv_m)
                w_after = words[prefix_mat]
                full_word = (idx, *w_after)
                assert apply_word(actions, full_word) == g
                prod_rate = F(1)
                for step in full_word:
                    prod_rate *= rates[step]
                assert prod_rate == 0
        else:
            # Strict contraction: apply idx^(order) first (action I, rate r^order), then w_g.
            assert abs(r ** order) < 1
            for g, w_g in words.items():
                full_word = (idx,) * order + w_g
                assert apply_word(actions, full_word) == g
    return len(words)


def verify_review63_gain_regimes():
    """Exercise all six Review 63 gain regimes, edge cases, and controls."""
    rot = ((F(3, 5), F(-4, 5)), (F(4, 5), F(3, 5)))
    u2 = identity(2)
    flip = ((F(-1), F(0)), (F(0), F(1)))
    rot90 = ((F(0), F(-1)), (F(1), F(0)))
    guard = [((1, 0), 2)]

    # Test cases across Regimes 2, 4, 5, 6 (finite-domain regimes).
    cases = [
        ("all_neutral", u2, [(rot90, 1)], guard),
        ("mixed_sign_subcase_a", u2, [(rot90, -2)], guard),
        ("mixed_sign_subcase_b_contr", u2, [(flip, F(-1, 2)), (rot90, 2)], guard),
        ("mixed_sign_subcase_b_unit", u2, [(flip, -1), (rot90, 2)], guard),
        ("nonneg_exp_contr", u2, [(rot90, F(1, 2)), (flip, 2)], guard),
        ("nonneg_exp_reset", u2, [(rot90, 0), (flip, 2)], guard),
        ("nonexp_contr_signed", u2, [(flip, F(-1, 2)), (rot90, F(3, 4))], guard),
        ("nonexp_signed_unit", u2, [(flip, -1), (rot90, 1)], guard),
        ("nonexp_reset_contr", u2, [(rot90, 0), (flip, F(1, 2))], guard),
        ("all_reset", u2, [(rot90, 0), (flip, 0)], guard),
        ("empty_domain_mixed_sign", u2, [(u2, -2)], [((1, 0), -1), ((-1, 0), -1)]),
        ("empty_domain_nonneg_contr", u2, [(u2, 2), (u2, F(1, 2))], [((1, 0), -1), ((-1, 0), -1)]),
        ("zero_observable_dim", u2, [(rot, F(1, 2)), (rot, 2)], [((0, 0), 1)]),
    ]
    checked = 0
    for label, metric, fields, guards_in in cases:
        b, maps, rates, factored, _, primal = observable(metric, fields, guards_in)
        regime = classify_gains(rates)
        if regime == "all_neutral":
            allowed, _, _, saturated = SIGNED["neutral_reduction"](maps, rates, factored, primal)
            rows = {(a, F(1), c) for a, c in saturated}
            verify_finite_domain_inductive(allowed, rows, maps, rates, factored)
            actions = [
                transpose(tuple(coordinates(mv(m, v), allowed) for v in allowed)) if allowed else ()
                for m in maps
            ]
            verify_positive_word_reachability(actions, rates)
            assert SIGNED["decide"](metric, fields, guards_in, [((0, 0), -1)])[0] == "typable"
            assert SIGNED["decide"](metric, fields, guards_in, [((0, 0), -3)])[0] == "neutral guard failure"
            assert SIGNED["decide"](metric, fields, guards_in, [((0, 0), 0)], [((1, 0), 0)])[0] == "neutral guard failure"
            assert SIGNED["decide"](metric, fields, guards_in, [((0, 0), 0)], [((0, 0), 1)])[0] == "typable"
        else:
            basis, rows = SIGNED["finite_domain"](b, maps, rates, factored)
            verify_finite_domain_inductive(basis, rows, maps, rates, factored)
            actions = [
                transpose(tuple(coordinates(mv(m, v), basis) for v in basis)) if basis else ()
                for m in maps
            ]
            verify_positive_word_reachability(actions, rates)
            # Confirm all-reset includes both (I, +1) empty-word and (g, 0) rows for negative t.
            if label == "all_reset":
                assert SIGNED["decide"](metric, fields, guards_in, [((0, 0), -3)])[0] != "typable"
                assert SIGNED["decide"](metric, fields, guards_in, [((1, 0), -2)])[0] != "typable"
                assert SIGNED["decide"](metric, fields, guards_in, [((0, 0), -2)])[0] == "typable"
            if label == "nonneg_exp_reset":
                # Zero-slack recession generator: finite-orbit nonzero ray fails homogeneous guard; zero ray passes.
                assert SIGNED["decide"](metric, fields, guards_in, [((0, 0), 0)], [((1, 0), 0)])[0] != "typable"
                assert SIGNED["decide"](metric, fields, guards_in, [((0, 0), 0)], [((0, 0), 1)])[0] == "typable"
            if label.startswith("empty_domain"):
                assert SIGNED["decide"](metric, fields, guards_in, [((0, 0), 0)])[0] != "typable"
                assert SIGNED["decide"](metric, fields, guards_in, [((0, 0), 5)])[0] != "typable"
        checked += 1
    return checked


# ---------------------------------------------------------------------------
# 2. Independent negative obstruction and no-sign certifiers / verifiers
# ---------------------------------------------------------------------------

def find_minkowski_collision(vec_obs, maps):
    """Find (prime, w1, w2) witnessing infinite observable orbit on span{M_w vec_obs}."""
    cyc_basis = span([vec_obs], maps)
    if not cyc_basis:
        return None
    action = [transpose(tuple(coordinates(mv(m, b), cyc_basis) for b in cyc_basis)) for m in maps]
    prime = BASE["reduction_prime"](action)
    assert is_odd_prime(prime)
    unit = identity(len(cyc_basis))
    seen = {residue(unit, prime): (unit, ())}
    todo = deque([(unit, ())])
    while todo:
        g, word = todo.popleft()
        for idx, h in enumerate(action):
            gh = mm(h, g)
            key = residue(gh, prime)
            next_word = (*word, idx)
            if key in seen:
                prev_g, prev_word = seen[key]
                if prev_g != gh:
                    return prime, prev_word, next_word
            else:
                seen[key] = (gh, next_word)
                todo.append((gh, next_word))
    return None


def verify_negative_certificate(metric, fields, guards, cert):
    """Independently verify a zero-slack observable infinite-orbit obstruction.

    Does not call `strictly_expanding` or compute W; verifies strictly expanding
    gains, observable projection, guard margins, tight-guard cyclic orthogonality,
    odd-prime coprimality, and explicit collision word matrices directly from
    `(metric, fields, guards)`.
    """
    if not fields or not guards:
        raise CertificateError("fields and guards must be nonempty")
    rates_raw = [F(r) for _, r in fields]
    if not all(r > 1 for r in rates_raw):
        raise CertificateError("negative certificate requires strictly expanding fields (all r_e > 1)")
    metric_f = tuple(tuple(map(F, row)) for row in metric)
    if not positive_definite(metric_f):
        raise CertificateError("metric must be positive definite")
    for m, _ in fields:
        mf = tuple(tuple(map(F, row)) for row in m)
        if mm(transpose(mf), mm(metric_f, mf)) != metric_f:
            raise CertificateError("field does not preserve supplied quadratic metric")

    b, maps, rates, factored, dual, primal = observable(metric, fields, guards)
    k = len(b)
    if k == 0:
        raise CertificateError("zero observable dimension always admits a greatest typing")

    q_raw, v_raw, delta, lam, prime, w1, w2 = cert
    q_raw = tuple(map(F, q_raw))
    v_raw = tuple(map(F, v_raw))
    delta = F(delta)
    lam = F(lam)
    if len(q_raw) != len(metric) or len(v_raw) != len(metric):
        raise CertificateError("certificate vector dimension mismatch")
    if lam not in (F(0), F(1)):
        raise CertificateError("lambda must be 0 or 1")
    if delta <= 0:
        raise CertificateError("delta must be strictly positive")

    q_obs = mv(b, q_raw)
    v_obs = mv(b, v_raw)

    # 1. q_obs is fixed by every observable field matrix M_e.
    for m in maps:
        if mv(m, q_obs) != q_obs:
            raise CertificateError("q is not fixed by all observable field matrices")

    # 2. Check all guards at (q_obs, lam) and Cauchy-Schwarz margin / cyclic orthogonality for v_obs.
    v_norm2 = dot(v_obs, mv(primal, v_obs))
    for a, c in factored:
        slack = c * lam - dot(a, q_obs)
        if slack < 0:
            raise CertificateError("guard violated at fixed base (q, lam)")
        if slack == 0:
            cyc_rows = span([a], [transpose(m) for m in maps])
            if any(dot(row, v_obs) != 0 for row in cyc_rows):
                raise CertificateError("perturbation v is not orthogonal to tight guard cyclic span")
        else:
            a_norm2 = dot(a, mv(dual, a))
            if delta * delta * a_norm2 * v_norm2 > slack * slack:
                raise CertificateError("Cauchy-Schwarz squared margin exceeded for strict guard")

    # 3. Verify infinite observable orbit of p*_obs = q_obs + delta * v_obs via odd-prime collision.
    p_obs = tuple(qi + delta * vi for qi, vi in zip(q_obs, v_obs))
    cyc_basis = span([p_obs], maps)
    if not cyc_basis:
        raise CertificateError("observable cyclic span of p* is trivial")
    restricted = [transpose(tuple(coordinates(mv(m, vec), cyc_basis) for vec in cyc_basis)) for m in maps]

    if not is_odd_prime(prime):
        raise CertificateError("collision modulus must be an odd prime")
    for m in restricted:
        for mat in (m, inverse(m)):
            for row in mat:
                for entry in row:
                    if entry.denominator % prime == 0:
                        raise CertificateError("collision prime divides matrix or inverse denominator")

    for word in (w1, w2):
        if any((not isinstance(idx, int) or idx < 0 or idx >= len(restricted)) for idx in word):
            raise CertificateError("collision word contains invalid field index")

    g1 = apply_word(restricted, w1)
    g2 = apply_word(restricted, w2)
    if g1 == g2:
        raise CertificateError("collision word matrices are equal (no infinite-order witness)")
    if residue(g1, prime) != residue(g2, prime):
        raise CertificateError("collision word matrices are not congruent modulo prime")

    return {
        "p_obs": p_obs,
        "lam": lam,
        "prime": prime,
        "w1": w1,
        "w2": w2,
        "cyclic_dim": len(cyc_basis),
    }


def build_negative_certificate(metric, fields, guards):
    """Construct an independent negative obstruction certificate when the criterion fails."""
    if not all(F(r) > 1 for _, r in fields):
        return None
    b, maps, rates, factored, dual, primal = observable(metric, fields, guards)
    k = len(b)
    if k == 0:
        return None
    finite, _ = M64["strictly_expanding"](maps, factored)
    if finite:
        return None

    # Reconstruct W to solve for a separating fixed vector (q_obs, lam) and moving v_obs.
    n = k + 1
    unit = identity(n)
    normals = [(*a, -c) for a, c in factored] + [(F(0),) * k + (F(-1),)]
    actions = [tuple((*row, F(0)) for row in transpose(m)) + (unit[-1],) for m in maps]
    fixed_eq = [tuple(x - y for x, y in zip(row, e)) for m in actions for row, e in zip(m, unit)]
    _, fixed = linear_solutions(fixed_eq, [0] * len(fixed_eq), n)
    differences = [tuple(x - y for x, y in zip(col, e)) for m in actions for col, e in zip(transpose(m), unit)]
    moving = span(differences, [])
    decomposition = [*fixed, *moving]
    projections = [coordinates(a, decomposition)[:len(fixed)] for a in normals]
    rev_flags = [M64["in_cone"](tuple(-x for x in f), projections) for f in projections]
    reversible = [a for a, inc in zip(normals, rev_flags) if inc]
    w_space = span(reversible, actions)

    # Scale-invariant QF_LRA solve: keep lam >= 0 unconstrained, enforce <= -1 on A_+, then normalize.
    qv = [z3.Real(f"q_{j}") for j in range(k)]
    lam_var = z3.Real("lam")
    s = z3.SolverFor("QF_LRA")
    s.add(lam_var >= 0)
    for m in maps:
        for i in range(k):
            s.add(sum(zval(m[i][j]) * qv[j] for j in range(k)) == qv[i])
    for wvec in w_space:
        s.add(sum(zval(wvec[j]) * qv[j] for j in range(k)) + zval(wvec[k]) * lam_var == 0)
    for a, inc in zip(normals, rev_flags):
        expr = sum(zval(a[j]) * qv[j] for j in range(k)) + zval(a[k]) * lam_var
        if inc:
            s.add(expr == 0)
        else:
            s.add(expr <= -1)
    res = s.check()
    if res != z3.sat:
        return None
    mdl = s.model()
    q_sol = tuple(mdl.eval(v, model_completion=True).as_fraction() for v in qv)
    lam_sol = mdl.eval(lam_var, model_completion=True).as_fraction()
    if lam_sol > 0:
        q_obs = tuple(x / lam_sol for x in q_sol)
        lam_val = F(1)
    else:
        q_obs = q_sol
        lam_val = F(0)

    # Choose v_obs orthogonal to p-components of W with infinite observable orbit.
    w_p_rows = [wvec[:-1] for wvec in w_space]
    _, w_orth0 = linear_solutions(w_p_rows, [0] * len(w_p_rows), k)
    v_obs = next((vec for vec in w_orth0 if finite_orbit(vec, maps) is None), None)
    if v_obs is None:
        return None

    v_norm2 = dot(v_obs, mv(primal, v_obs))
    delta = F(1)
    for a, c in factored:
        slack = c * lam_val - dot(a, q_obs)
        if slack > 0:
            a_norm2 = dot(a, mv(dual, a))
            while delta * delta * a_norm2 * v_norm2 > slack * slack:
                delta /= 2

    p_obs = tuple(qi + delta * vi for qi, vi in zip(q_obs, v_obs))
    coll = find_minkowski_collision(p_obs, maps)
    if coll is None:
        return None
    prime, w1, w2 = coll
    q_raw = right_inverse_lift(b, q_obs)
    v_raw = right_inverse_lift(b, v_obs)
    return (q_raw, v_raw, delta, lam_val, prime, w1, w2)


def verify_mixed_negative_certificate(metric, fields, guards, cert):
    """Verify a negative obstruction certificate for a mixed neutral + expanding system."""
    b, maps, rates, factored, _, primal = observable(metric, fields, guards)
    if classify_gains(rates) != "mixed_neutral_expanding":
        raise CertificateError("mixed negative certificate requires min(r_e)=1 < max(r_e)")
    _, red_metric, moves, saturated = SIGNED["neutral_reduction"](maps, rates, factored, primal)
    return verify_negative_certificate(red_metric, moves, saturated, cert)


def build_no_sign_certificate(metric, fields, guards):
    """Construct a strict fixed point p0 proving raw unfolding never derives t >= 0."""
    if not all(F(r) > 1 for _, r in fields):
        return None
    b, maps, _, factored, _, _ = observable(metric, fields, guards)
    k = len(b)
    if k == 0:
        if all(c > 0 for _, c in factored):
            return (F(0),) * len(metric)
        return None
    pv = [z3.Real(f"p0_{j}") for j in range(k)]
    s = z3.SolverFor("QF_LRA")
    for m in maps:
        for i in range(k):
            s.add(sum(zval(m[i][j]) * pv[j] for j in range(k)) == pv[i])
    for a, c in factored:
        s.add(sum(zval(a[j]) * pv[j] for j in range(k)) < zval(c))
    if s.check() != z3.sat:
        return None
    mdl = s.model()
    p0_obs = tuple(mdl.eval(v, model_completion=True).as_fraction() for v in pv)
    return right_inverse_lift(b, p0_obs)


def verify_no_sign_certificate(metric, fields, guards, p0_raw):
    """Independently verify p0 satisfies M_e(B p0) = B p0 and b_i(B p0) < c_i strictly."""
    if not fields or not guards:
        raise CertificateError("fields and guards must be nonempty")
    if not all(F(r) > 1 for _, r in fields):
        raise CertificateError("no-sign certificate requires strictly expanding fields")
    metric_f = tuple(tuple(map(F, row)) for row in metric)
    if not positive_definite(metric_f):
        raise CertificateError("metric must be positive definite")
    for m, _ in fields:
        mf = tuple(tuple(map(F, row)) for row in m)
        if mm(transpose(mf), mm(metric_f, mf)) != metric_f:
            raise CertificateError("field does not preserve supplied quadratic metric")
    p0_raw = tuple(map(F, p0_raw))
    if len(p0_raw) != len(metric):
        raise CertificateError("p0 dimension mismatch")
    b, maps, _, factored, _, _ = observable(metric, fields, guards)
    p0_obs = mv(b, p0_raw)
    for m in maps:
        if mv(m, p0_obs) != p0_obs:
            raise CertificateError("p0 is not fixed by all observable field matrices")
    margins = []
    for a, c in factored:
        margin = c - dot(a, p0_obs)
        if margin <= 0:
            raise CertificateError("guard is not strictly satisfied at p0")
        margins.append(margin)
    return min(margins)


# ---------------------------------------------------------------------------
# 3. Composable bounded unfolding and three-valued certification driver
# ---------------------------------------------------------------------------

def bounded_unfolding_check(metric, fields, guards, max_layers=16):
    """Run separate bounded Z3 unfolding checks for existence (with t>=0) and raw sign/closure.

    Unresolved bounded searches always return `undecided`, never `certified_negative`.
    """
    b, maps, rates, factored, _, _ = observable(metric, fields, guards)
    if not all(r > 1 for r in rates):
        raise ValueError("bounded_unfolding_check requires strictly expanding fields")
    k = len(b)
    xs = [z3.Real(f"x_{i}") for i in range(k)]
    t = z3.Real("t")

    def atom(a, c, r):
        lhs = sum(zval(coeff) * x for coeff, x in zip(a, xs))
        return lhs <= zval(c) + zval(r) * t

    with_sign = z3.SolverFor("QF_LRA")
    with_sign.add(t >= 0)
    raw = z3.SolverFor("QF_LRA")

    # Retain BOTH minimum and maximum gains per (a, c) key: r_min is strongest for t >= 0,
    # while r_max is strongest for t < 0. By slope_interval, the endpoint pair is exact for
    # all literal words at that depth across every sign of t.
    layer_bounds = {}
    for a, c in factored:
        layer_bounds[(a, c)] = (F(1), F(1))

    existence_depth = None
    sign_depth = None
    raw_depth = None

    for depth in range(max_layers + 1):
        sign_layer_formula = z3.And(*[atom(a, c, r_lo) for (a, c), (r_lo, _) in layer_bounds.items()])
        raw_atoms = []
        for (a, c), (r_lo, r_hi) in layer_bounds.items():
            raw_atoms.append(atom(a, c, r_lo))
            if r_hi != r_lo:
                raw_atoms.append(atom(a, c, r_hi))
        raw_layer_formula = z3.And(*raw_atoms)

        if existence_depth is None:
            with_sign.push()
            with_sign.add(z3.Not(sign_layer_formula))
            res = with_sign.check()
            with_sign.pop()
            if res == z3.unknown:
                raise AssertionError(f"Z3 unknown in existence check: {with_sign.reason_unknown()}")
            if res == z3.unsat:
                existence_depth = depth

        if raw_depth is None and depth > 0:
            raw.push()
            raw.add(z3.Not(raw_layer_formula))
            res_raw = raw.check()
            raw.pop()
            if res_raw == z3.unknown:
                raise AssertionError(f"Z3 unknown in raw check: {raw.reason_unknown()}")
            if res_raw == z3.unsat:
                raw_depth = depth

        # Depth == max_layers only tests whether layers 0..max_layers-1 imply their
        # successor; it is not added to the retained prefix or sign-derivation budget.
        if depth == max_layers:
            break

        with_sign.add(sign_layer_formula)
        raw.add(raw_layer_formula)

        if sign_depth is None:
            raw.push()
            raw.add(t < 0)
            res_sign = raw.check()
            raw.pop()
            if res_sign == z3.unknown:
                raise AssertionError(f"Z3 unknown in sign check: {raw.reason_unknown()}")
            if res_sign == z3.unsat:
                sign_depth = depth + 1  # number of layers (0..depth) needed to imply t >= 0

        if existence_depth is not None and sign_depth is not None and raw_depth is not None:
            break

        next_bounds = {}
        for (a, c), (r_lo, r_hi) in layer_bounds.items():
            for m, rate in zip(maps, rates):
                key = (mv(transpose(m), a), c)
                cand_lo = r_lo * rate
                cand_hi = r_hi * rate
                if key not in next_bounds:
                    next_bounds[key] = (cand_lo, cand_hi)
                else:
                    old_lo, old_hi = next_bounds[key]
                    next_bounds[key] = (min(old_lo, cand_lo), max(old_hi, cand_hi))
        layer_bounds = next_bounds

    existence_v = (
        ("certified_positive", f"closed with t>=0 at {existence_depth} layers")
        if existence_depth is not None
        else ("undecided", f"no closure with t>=0 within {max_layers} layers")
    )
    sign_v = (
        ("certified_positive", f"raw layers derived t>=0 at {sign_depth} layers")
        if sign_depth is not None
        else ("undecided", f"raw layers did not derive t>=0 within {max_layers} layers")
    )
    raw_v = (
        ("certified_positive", f"raw unfolding closed at {raw_depth} layers with t>=0 derived")
        if (raw_depth is not None and sign_depth is not None)
        else ("undecided", f"raw unfolding unresolved within {max_layers} layers")
    )
    return {
        "existence": existence_v,
        "sign": sign_v,
        "raw_stabilization": raw_v,
        "existence_depth": existence_depth,
        "sign_depth": sign_depth,
        "raw_depth": raw_depth,
    }


def certify_system(metric, fields, guards, max_layers=16):
    """Three-valued certification keyed by question: existence, sign, raw_stabilization."""
    metric_f = tuple(tuple(map(F, row)) for row in metric)
    if not fields or not guards or not positive_definite(metric_f):
        reason = "outside isometric/positive-definite class"
        return {
            "regime": "outside_class",
            "existence": ("undecided", reason),
            "sign": ("undecided", reason),
            "raw_stabilization": ("undecided", reason),
        }
    for m, _ in fields:
        mf = tuple(tuple(map(F, row)) for row in m)
        if mm(transpose(mf), mm(metric_f, mf)) != metric_f:
            reason = "field does not preserve supplied quadratic metric"
            return {
                "regime": "outside_class",
                "existence": ("undecided", reason),
                "sign": ("undecided", reason),
                "raw_stabilization": ("undecided", reason),
            }

    b, maps, rates, factored, _, primal = observable(metric, fields, guards)
    regime = classify_gains(rates)

    if regime in ("all_neutral", "mixed_sign_expanding", "nonneg_expanding_contracting", "nonexpanding_sub_unit"):
        if regime == "all_neutral":
            allowed, _, _, saturated = SIGNED["neutral_reduction"](maps, rates, factored, primal)
            rows = {(a, F(1), c) for a, c in saturated}
            verify_finite_domain_inductive(allowed, rows, maps, rates, factored)
        else:
            basis, rows = SIGNED["finite_domain"](b, maps, rates, factored)
            verify_finite_domain_inductive(basis, rows, maps, rates, factored)
        return {
            "regime": regime,
            "existence": ("certified_positive", "by theorem; finite-domain rows checked inductive"),
            "sign": ("undecided", "outside strictly expanding raw-unfolding scope"),
            "raw_stabilization": ("undecided", "outside strictly expanding raw-unfolding scope"),
        }

    if regime == "mixed_neutral_expanding":
        _, red_metric, moves, saturated = SIGNED["neutral_reduction"](maps, rates, factored, primal)
        obs = bounded_unfolding_check(red_metric, moves, saturated, max_layers=max_layers)
        existence_v = obs["existence"]
        if existence_v[0] == "undecided":
            cert = build_negative_certificate(red_metric, moves, saturated)
            if cert is not None:
                info = verify_mixed_negative_certificate(metric, fields, guards, cert)
                existence_v = (
                    "certified_negative",
                    f"verified mixed obstruction on U (lam={info['lam']}, prime={info['prime']})",
                )
        return {
            "regime": regime,
            "existence": existence_v,
            "sign": ("undecided", "outside strictly expanding raw-unfolding scope"),
            "raw_stabilization": ("undecided", "outside strictly expanding raw-unfolding scope"),
        }

    # Regime 1: strictly expanding.
    obs = bounded_unfolding_check(metric, fields, guards, max_layers=max_layers)
    existence_v = obs["existence"]
    sign_v = obs["sign"]

    if existence_v[0] == "undecided":
        cert = build_negative_certificate(metric, fields, guards)
        if cert is not None:
            info = verify_negative_certificate(metric, fields, guards, cert)
            existence_v = (
                "certified_negative",
                f"verified obstruction (lam={info['lam']}, prime={info['prime']})",
            )

    if sign_v[0] == "undecided":
        p0 = build_no_sign_certificate(metric, fields, guards)
        if p0 is not None:
            margin = verify_no_sign_certificate(metric, fields, guards, p0)
            sign_v = ("certified_negative", f"verified fixed point p0 (min margin={margin})")

    if existence_v[0] == "certified_positive" and sign_v[0] == "certified_positive":
        if obs["raw_stabilization"][0] == "certified_positive":
            raw_v = obs["raw_stabilization"]
        else:
            raw_v = ("certified_positive", "existence and sign each certified positive")
    elif existence_v[0] == "certified_negative" or sign_v[0] == "certified_negative":
        raw_v = ("certified_negative", f"refuted by existence={existence_v[0]}, sign={sign_v[0]}")
    else:
        raw_v = ("undecided", "existence or sign unresolved within layer bound")

    return {
        "regime": regime,
        "existence": existence_v,
        "sign": sign_v,
        "raw_stabilization": raw_v,
        "existence_depth": obs["existence_depth"],
        "sign_depth": obs["sign_depth"],
    }


# ---------------------------------------------------------------------------
# 4. Five-layer exact identities, floor analysis, closed-form breaker, 45-suite
# ---------------------------------------------------------------------------

def check_five_layer_identities(w_sign, w_a5, w_b5, expected_sign_t=F(-29)):
    """Exact Fraction verification of the five-layer sign and closure identities."""
    rt = ((F(3, 5), F(4, 5)), (F(-4, 5), F(3, 5)))
    na, nb = (F(1), F(0)), (F(0), F(1))
    # Shifted coordinates (x, y, u, t) where u = z - 1; rows are LHS <= 0.
    a_rows, b_rows = [], []
    for k in range(6):
        a_rows.append((na[0], na[1], F(1), -F(2 ** k)))
        b_rows.append((nb[0], nb[1], F(-1), -F(2 ** k)))
        na, nb = mv(rt, na), mv(rt, nb)

    def combine(weights, max_depth):
        acc = [F(0), F(0), F(0), F(0)]
        for kind, depth, w in weights:
            if kind not in ("A", "B"):
                raise CertificateError(f"invalid row kind: {kind!r}")
            if not isinstance(depth, int) or isinstance(depth, bool) or not (0 <= depth <= max_depth):
                raise CertificateError(f"premise depth {depth} outside allowed range 0..{max_depth}")
            if F(w) < 0:
                raise CertificateError("Farkas weight must be nonnegative")
            row = a_rows[depth] if kind == "A" else b_rows[depth]
            for j in range(4):
                acc[j] += F(w) * row[j]
        return tuple(acc)

    expected_sign_t = F(expected_sign_t)
    if expected_sign_t >= 0:
        raise CertificateError("expected_sign_t must be strictly negative")
    sign_vec = combine(w_sign, max_depth=2)
    if sign_vec != (0, 0, 0, expected_sign_t):
        raise CertificateError(f"sign identity failed: expected (0, 0, 0, {expected_sign_t}), got {sign_vec}")

    a5_lhs = tuple(F(140) * x for x in a_rows[5])
    if combine(w_a5, max_depth=4) != a5_lhs:
        raise CertificateError("A_5 closure identity failed")

    b5_lhs = tuple(F(820) * x for x in b_rows[5])
    if combine(w_b5, max_depth=4) != b5_lhs:
        raise CertificateError("B_5 closure identity failed")

    # Zero-slack section forced by the positive support of w_sign:
    # at t = 0 every summand with positive weight must vanish.
    eq_rows = [(a_rows[d] if k == "A" else b_rows[d])[:3] for k, d, w in w_sign if F(w) > 0]
    sol = linear_solutions(eq_rows, [0] * len(eq_rows), 3)
    assert sol is not None and sol[0] == (0, 0, 0) and sol[1] == []

    # Check depth-4 witness (-11, -5, -5, 1) -> u = -6 and its tau-scaled family.
    for tau in (F(1, 10), F(1, 2), F(1), F(5)):
        pt = (F(-11) * tau, F(-5) * tau, F(-6) * tau, tau)
        for k in range(4):
            assert dot(a_rows[k], pt) <= 0 and dot(b_rows[k], pt) <= 0
        assert dot(b_rows[4], pt) == F(81, 625) * tau > 0
    return a_rows, b_rows


def check_plane_floor_certificate(c0, c4, tau):
    """Exact Fraction verification of 2D x <= 1 + t with floor t >= tau (6 layers)."""
    c0, c4, tau = F(c0), F(c4), F(tau)
    if c0 < 0 or c4 < 0:
        raise CertificateError("Farkas weights must be nonnegative")
    rt = ((F(3, 5), F(4, 5)), (F(-4, 5), F(3, 5)))
    ns = [(F(1), F(0))]
    for _ in range(6):
        ns.append(mv(rt, ns[-1]))
    # Normal identity: n_6 = c0 * n_0 + c4 * n_4.
    comb = (c0 * ns[0][0] + c4 * ns[4][0], c0 * ns[0][1] + c4 * ns[4][1])
    if comb != ns[6]:
        raise CertificateError(f"normal identity failed: {comb} != {ns[6]}")
    # RHS inequality: c0*(1 + t) + c4*(1 + 16*t) <= 1 + 64*t for all t >= tau.
    # Equivalent to: (64 - c0 - 16*c4) >= 0 and (64 - c0 - 16*c4)*tau >= (c0 + c4 - 1).
    slope_gap = F(64) - (c0 + F(16) * c4)
    const_excess = (c0 + c4) - F(1)
    if slope_gap < 0 or slope_gap * tau < const_excess:
        raise CertificateError(
            f"floor intercept inequality failed for tau={tau} (needs tau >= {const_excess / slope_gap})"
        )
    # Exact 5-layer witness (2, 34, 1) at tau <= 1.
    if tau <= 1:
        for k in range(5):
            assert dot(ns[k], (F(2), F(34))) <= F(1) + F(2 ** k)
        assert dot(ns[5], (F(2), F(34))) - (F(1) + F(32)) == F(469, 625)
    return const_excess / slope_gap


def verify_widened_floor_sweep():
    """Verify {g1, g2'} (c=1, 2): negative without floor; exact closure + lower witness for tau > 0."""
    rot = ((F(3, 5), F(-4, 5)), (F(4, 5), F(3, 5)))
    block = ((*rot[0], F(0)), (*rot[1], F(0)), (F(0), F(0), F(1)))
    eye3 = identity(3)
    guards2 = [((F(1), F(0), F(1)), F(1)), ((F(0), F(1), F(-1)), F(2))]

    # Without floor: independently certified negative with lambda = 1.
    res_no_floor = certify_system(eye3, [(block, F(2))], guards2, max_layers=16)
    assert res_no_floor["existence"][0] == "certified_negative"
    assert res_no_floor["sign"][0] == "certified_negative"

    # With floor t >= tau: verify exact closure depth AND exact Fraction lower-bound witness.
    expected = [(F(1), 5), (F(1, 2), 5), (F(1, 10), 6), (F(1, 100), 7)]
    witnesses = {}
    for tau, want_depth in expected:
        guards_tau = [*guards2, ((F(0), F(0), F(0)), -tau)]
        obs = bounded_unfolding_check(eye3, [(block, F(2))], guards_tau, max_layers=16)
        assert obs["existence"][0] == "certified_positive"
        assert obs["existence_depth"] == want_depth, (tau, obs["existence_depth"], want_depth)

        # Extract a rational witness passing t >= tau and depths 0..(want_depth-2) while failing want_depth-1.
        xs = z3.Reals("wx wy wz")
        t = z3.Real("wt")
        s = z3.SolverFor("QF_LRA")
        s.add(t >= zval(tau))
        rows = [(a, c, F(1)) for a, c in guards2]
        history = []
        for _ in range(want_depth - 1):
            history.append(rows)
            for a, c, r in rows:
                s.add(sum(zval(v) * u for v, u in zip(a, xs)) <= zval(c) + zval(r) * t)
            rows = [(mv(transpose(block), a), c, r * 2) for a, c, r in rows]
        last_layer = rows
        s.add(z3.Not(z3.And(*[sum(zval(v) * u for v, u in zip(a, xs)) <= zval(c) + zval(r) * t for a, c, r in last_layer])))
        assert s.check() == z3.sat
        mdl = s.model()
        w_pt = tuple(mdl.eval(v, model_completion=True).as_fraction() for v in (*xs, t))
        # Independent exact Fraction verification of the lower-bound witness.
        assert w_pt[3] >= tau
        for layer in history:
            for a, c, r in layer:
                assert dot(a, w_pt[:3]) <= c + r * w_pt[3]
        violations = [dot(a, w_pt[:3]) - (c + r * w_pt[3]) for a, c, r in last_layer]
        assert max(violations) > 0
        witnesses[tau] = (want_depth, w_pt, max(violations))
    return witnesses


def verify_featured_negative_and_breaker():
    """Route featured x+z<=1+t through verify_negative_certificate, Gaussian mod-5, and depth-m breaker."""
    rot = ((F(3, 5), F(-4, 5)), (F(4, 5), F(3, 5)))
    rt = transpose(rot)
    block = ((*rot[0], F(0)), (*rot[1], F(0)), (F(0), F(0), F(1)))
    eye3 = identity(3)
    g1 = [((F(1), F(0), F(1)), F(1))]
    g1_floor1 = [*g1, ((F(0), F(0), F(0)), F(-1))]

    # Route the featured recession obstruction q=(0,0,-2), v=(1,0,0), delta=1, lam=0 directly through the verifier.
    # On span{(1,0,0)}, R^4 = I mod 3 while R^4 != I over Q.
    for guards_variant in (g1, g1_floor1):
        featured_cert = (
            (F(0), F(0), F(-2)),
            (F(1), F(0), F(0)),
            F(1),
            F(0),
            3,
            (),
            (0, 0, 0, 0),
        )
        info = verify_negative_certificate(eye3, [(block, F(2))], guards_variant, featured_cert)
        assert info["lam"] == 0 and info["prime"] == 3

    # Independent Gaussian-integer mod-5 check (thesis-review-60.md#coverage): (3 + 4i)^k == 3 + 4i (mod 5).
    re, im = 3, 4
    for _ in range(1, 31):
        assert re % 5 == 3 and im % 5 == 4
        re, im = 3 * re - 4 * im, 3 * im + 4 * re

    # Closed-form depth-m breaker at t = 1 for horizons well past 16.
    ns = [(F(1), F(0))]
    for _ in range(26):
        ns.append(mv(rt, ns[-1]))
    for m in (1, 5, 17, 25):
        nm = ns[m]
        for k in range(m):
            assert dot(ns[k], nm) <= F(1) - F(1, 5 ** m)
        s_val = F(5 ** m) * F(2 ** m + 1)
        px, py = s_val * nm[0], s_val * nm[1]
        z_val = F(2) + F(2 ** m) - s_val
        for k in range(m):
            lhs = ns[k][0] * px + ns[k][1] * py + z_val
            assert lhs <= F(1) + F(2 ** k) - F(2 ** k)
            assert lhs < F(1) + F(2 ** k)
        assert nm[0] * px + nm[1] * py + z_val - (F(1) + F(2 ** m)) == F(1)


def verify_neutral_saturation_transfer():
    """Verify U vs L_H, neutral prefix/suffix saturation, U={0}, reflection flip, and mixed negative."""
    rot = ((F(3, 5), F(-4, 5)), (F(4, 5), F(3, 5)))
    block = ((*rot[0], F(0)), (*rot[1], F(0)), (F(0), F(0), F(1)))
    mix = ((F(0), F(0), F(1)), (F(0), F(1), F(0)), (F(1), F(0), F(0)))
    eye3 = identity(3)
    eye2 = identity(2)

    # 1. U vs L_H: (0,0,1) is in L_H (fixed by neutral rotation) yet escapes via mix into rotating plane.
    hrows, _ = finite_orbit_subspace([block])
    _, lh_basis = linear_solutions(hrows, [0] * len(hrows), 3)
    assert coordinates((F(0), F(0), F(1)), lh_basis) is not None
    allowed, _, _, _ = SIGNED["neutral_reduction"]([block, mix], [F(1), F(2)], [((F(1), F(0), F(0)), F(1))], eye3)
    assert allowed == []
    assert coordinates(mv(mix, (F(0), F(0), F(1))), lh_basis) is None

    # 2. Neutral suffix control: flip (r=1) + rot (r=2), guard x <= 1 + t.
    # Caller (-1, 2, 1): at depth 0, flip gives (1, 2) -> x=1 <= 2 (safe).
    # After turn: (-1, 2) -> (-11/5, 2/5) (x = -11/5 <= 3), flip suffix gives (11/5, 2/5) -> x = 11/5 <= 3.
    # Caller (-1, 3, 1): at depth 0, x=-1 <= 2 and flip x=1 <= 2 (passes neutral prefix!).
    # After turn: (-1, 3) -> (-3 + (-12)/5?) = (-3/5 - 12/5, -4/5 + 9/5) = (-3, 1) -> x = -3 <= 3 (passes!),
    # flip suffix gives (3, 1) -> x = 3 <= 3. Try (-2, 3, 1): depth 0 x=-2, flip x=2 <= 2 (passes!),
    # after turn: (-2, 3) -> (-6/5 - 12/5, -8/5 + 9/5) = (-18/5, 1/5) -> x = -18/5 <= 3 (passes without suffix!),
    # flip suffix gives (+18/5, 1/5) -> x = 18/5 = 3.6 > 3 (FAILS!).
    flip = ((F(-1), F(0)), (F(0), F(1)))
    caller_suffix = (F(-2), F(3))
    assert caller_suffix[0] <= 2 and mv(flip, caller_suffix)[0] <= 2
    after_turn = mv(rot, caller_suffix)
    assert after_turn[0] <= 3  # passes without neutral suffix
    assert mv(flip, after_turn)[0] == F(18, 5) > 3  # fails with neutral suffix
    assert SIGNED["decide"](eye2, [(flip, F(1)), (rot, F(2))], [((F(1), F(0)), F(1))], [(caller_suffix, F(1))])[0] != "typable"

    # 3. Fifth separation (U = {0}): neutral dense rotation + identity expander, guard x <= 1 + t.
    res_u0 = certify_system(eye2, [(rot, F(1)), (eye2, F(2))], [((F(1), F(0)), F(1))], max_layers=8)
    assert res_u0["regime"] == "mixed_neutral_expanding"
    assert res_u0["existence"][0] == "certified_positive"
    assert res_u0["sign"][0] == "undecided"
    # Raw unfolding admits (1/4, 0, 20) at every depth (norm 1/4 <= 1 + 2^k * 20), yet it is not typable.
    pt = (F(1, 4), F(0))
    for _ in range(30):
        assert pt[0] <= F(1) + F(20)
        pt = mv(rot, pt)
    assert SIGNED["decide"](eye2, [(rot, F(1)), (eye2, F(2))], [((F(1), F(0)), F(1))], [((F(1, 4), F(0)), F(20))])[0] != "typable"

    # 4. Finite neutral reflection flipping greatest-type existence from False to True.
    flip_z = ((F(1), F(0), F(0)), (F(0), F(1), F(0)), (F(0), F(0), F(-1)))
    for guards_flip in ([((F(1), F(0), F(1)), F(0))], [((F(1), F(0), F(1)), F(1)), ((F(0), F(0), F(0)), F(-1))]):
        before = certify_system(eye3, [(block, F(2))], guards_flip, max_layers=16)
        after = certify_system(eye3, [(block, F(2)), (flip_z, F(1))], guards_flip, max_layers=16)
        assert before["existence"][0] == "certified_negative"
        assert after["existence"][0] == "certified_positive"
        assert M64["greatest"](eye3, [(block, F(2))], guards_flip) is False
        assert M64["greatest"](eye3, [(block, F(2)), (flip_z, F(1))], guards_flip) is True
        # Independently verify the reduced closed greatest typing is also inductive under both original fields
        # (reflecting P* = S(P*) for greatest reduced typings).
        b_f, maps_f, rates_f, fact_f, _, primal_f = observable(eye3, [(block, F(2)), (flip_z, F(1))], guards_flip)
        allowed_f, red_m, moves_f, sat_f = SIGNED["neutral_reduction"](maps_f, rates_f, fact_f, primal_f)
        obs_red = bounded_unfolding_check(red_m, moves_f, sat_f, max_layers=16)
        assert obs_red["existence"][0] == "certified_positive"
        depth_f = obs_red["existence_depth"]
        # Reconstruct the closed reduced polyhedron in raw (x, y, z, t) coordinates.
        # On y_obs = B x_raw with y_obs = sum_j u_j allowed_f[j], u_j = coordinates(B x_raw, allowed_f).
        # Since U = R^3 here, allowed_f is an invertible 3x3 basis of the observable space.
        u_from_obs = inverse(transpose(allowed_f))
        u_from_raw = mm(u_from_obs, b_f)
        xs = z3.Reals("fx fy fz")
        t = z3.Real("ft")
        layer_r = [(a, c, F(1)) for a, c in sat_f]
        all_rows = []
        for _ in range(depth_f):
            all_rows.extend(layer_r)
            nxt = {}
            for a, c, r in layer_r:
                for m, rate in moves_f:
                    key = (mv(transpose(m), a), c)
                    nr = r * rate
                    if key not in nxt or nr < nxt[key]:
                        nxt[key] = nr
            layer_r = [(a, c, r) for (a, c), r in nxt.items()]
        raw_rows = [(mv(transpose(u_from_raw), a), c, r) for a, c, r in all_rows]
        def dom_expr(vec, t_e):
            return z3.And(
                t_e >= 0,
                *[sum(zval(v) * u for v, u in zip(a, vec)) <= zval(c) + zval(r) * t_e for a, c, r in raw_rows],
            )
        p_star = dom_expr(xs, t)
        for a_orig, c_orig in guards_flip:
            s = z3.SolverFor("QF_LRA")
            s.add(p_star, z3.Not(sum(zval(v) * u for v, u in zip(a_orig, xs)) <= zval(c_orig) + t))
            assert s.check() == z3.unsat
        for orig_m, orig_r in ((block, F(2)), (flip_z, F(1))):
            nxt_vec = [sum(zval(v) * u for v, u in zip(row, xs)) for row in orig_m]
            s = z3.SolverFor("QF_LRA")
            s.add(p_star, z3.Not(dom_expr(nxt_vec, zval(orig_r) * t)))
            assert s.check() == z3.unsat

    # 5. Mixed neutral + expanding negative system certified via verify_mixed_negative_certificate.
    block4 = (
        (F(3, 5), F(-4, 5), F(0), F(0)),
        (F(4, 5), F(3, 5), F(0), F(0)),
        (F(0), F(0), F(1), F(0)),
        (F(0), F(0), F(0), F(1)),
    )
    flip_w4 = (
        (F(1), F(0), F(0), F(0)),
        (F(0), F(1), F(0), F(0)),
        (F(0), F(0), F(1), F(0)),
        (F(0), F(0), F(0), F(-1)),
    )
    res_mixed_neg = certify_system(
        identity(4),
        [(block4, F(2)), (flip_w4, F(1))],
        [((F(1), F(0), F(1), F(1)), F(1))],
        max_layers=10,
    )
    assert res_mixed_neg["regime"] == "mixed_neutral_expanding"
    assert res_mixed_neg["existence"][0] == "certified_negative"
    assert M64["greatest"](identity(4), [(block4, F(2)), (flip_w4, F(1))], [((F(1), F(0), F(1), F(1)), F(1))]) is False


def verify_four_quadrants_and_45_suite():
    """Verify all four strictly expanding quadrants, no_finite_prefix, and all 45 two-guard systems."""
    rot = ((F(3, 5), F(-4, 5)), (F(4, 5), F(3, 5)))
    block = ((*rot[0], F(0)), (*rot[1], F(0)), (F(0), F(0), F(1)))
    both = ((*rot[0], F(0), F(0)), (*rot[1], F(0), F(0)), (F(0), F(0), *rot[0]), (F(0), F(0), *rot[1]))
    eye2, eye3, eye4 = identity(2), identity(3), identity(4)

    quadrants = [
        ("TT", eye3, [(block, F(2))], [((F(1), F(0), F(1)), F(1)), ((F(0), F(1), F(-1)), F(-1))], True, True),
        ("TF", eye2, [(eye2, F(2))], [((F(1), F(0)), F(1))], True, False),
        ("FT", eye4, [(both, F(2))], [((F(1), F(0), F(0), F(0)), F(0)), ((F(0), F(0), F(1), F(0)), F(1))], False, True),
        ("FF", eye2, [(rot, F(2))], [((F(1), F(0)), F(1))], False, False),
    ]
    for label, metric, fields, gs, want_ex, want_sign in quadrants:
        res = certify_system(metric, fields, gs, max_layers=16)
        assert (res["existence"][0] == "certified_positive") == want_ex, (label, res)
        assert (res["existence"][0] == "certified_negative") == (not want_ex), (label, res)
        assert (res["sign"][0] == "certified_positive") == want_sign, (label, res)
        assert (res["sign"][0] == "certified_negative") == (not want_sign), (label, res)
        assert (res["raw_stabilization"][0] == "certified_positive") == (want_ex and want_sign), (label, res)
        assert (res["raw_stabilization"][0] == "certified_negative") == (not (want_ex and want_sign)), (label, res)

    # Scalar no_finite_prefix check at t = -2^{-N} for N in {0, 1, 5, 20}.
    for n_bound in (0, 1, 5, 20):
        t_n = -F(1, 2 ** n_bound)
        assert t_n < 0
        for k in range(n_bound + 1):
            assert F(0) <= F(1) + F(2 ** k) * t_n
        assert F(1) + F(2 ** (n_bound + 1)) * t_n == F(-1) < 0

    # Full 45 two-guard suite: without floor AND with floor t >= 1, with closed-form negative check.
    atoms = [
        ((F(a), F(b), F(z)), F(c))
        for (a, b) in ((1, 0), (0, -1))
        for z, c in ((0, 0), (1, -1), (-1, -1), (1, 1), (-1, 1))
    ]
    pos_no_floor = neg_no_floor = 0
    pos_floor1 = neg_floor1 = 0
    bounded_undecided = 0

    for gs in combinations(atoms, 2):
        (_, _, z1), c1 = gs[0][0], gs[0][1]
        (_, _, z2), c2 = gs[1][0], gs[1][1]
        closed_neg_floor1 = (z1 != 0 and z2 != 0 and z1 * z2 > 0)
        closed_neg_no_floor = closed_neg_floor1 or (z1 * z2 < 0 and c1 + c2 > 0)

        # Bounded-only control on no-floor suite.
        bnd = bounded_unfolding_check(eye3, [(block, F(2))], gs, max_layers=16)
        if bnd["existence"][0] == "undecided":
            bounded_undecided += 1
        assert bnd["existence"][0] != "certified_negative"

        # Full certified run without floor.
        res0 = certify_system(eye3, [(block, F(2))], gs, max_layers=16)
        fin0, sign0 = M64["strictly_expanding"]([block], gs)
        assert fin0 == (not closed_neg_no_floor)
        assert (res0["existence"][0] == "certified_positive") == fin0
        assert (res0["existence"][0] == "certified_negative") == (not fin0)
        assert (res0["sign"][0] == "certified_positive") == sign0
        assert (res0["sign"][0] == "certified_negative") == (not sign0)
        if fin0:
            pos_no_floor += 1
        else:
            neg_no_floor += 1

        # Full certified run with floor t >= 1.
        gs_f1 = [*gs, ((F(0), F(0), F(0)), F(-1))]
        res1 = certify_system(eye3, [(block, F(2))], gs_f1, max_layers=16)
        fin1, sign1 = M64["strictly_expanding"]([block], gs_f1)
        assert fin1 == (not closed_neg_floor1)
        assert sign1 is True
        assert (res1["existence"][0] == "certified_positive") == fin1
        assert (res1["existence"][0] == "certified_negative") == (not fin1)
        assert res1["sign"][0] == "certified_positive"
        if fin1:
            pos_floor1 += 1
        else:
            neg_floor1 += 1

    assert (pos_no_floor, neg_no_floor, bounded_undecided) == (29, 16, 16)
    assert (pos_floor1, neg_floor1) == (33, 12)
    return (pos_no_floor, neg_no_floor, pos_floor1, neg_floor1)


# ---------------------------------------------------------------------------
# 5. Negative controls (every verifier must reject corrupted inputs loudly)
# ---------------------------------------------------------------------------

def expect_certificate_error(fn, expected_substring):
    try:
        fn()
    except CertificateError as err:
        assert expected_substring in str(err), f"expected {expected_substring!r}, got {err!r}"
        return
    raise AssertionError(f"expected CertificateError containing {expected_substring!r}, but call succeeded")


def verify_negative_controls():
    """Confirm every verifier rejects mutated certificates and bounded caps yield undecided."""
    rot = ((F(3, 5), F(-4, 5)), (F(4, 5), F(3, 5)))
    rot90 = ((F(0), F(-1)), (F(1), F(0)))
    block = ((*rot[0], F(0)), (*rot[1], F(0)), (F(0), F(0), F(1)))
    eye2, eye3 = identity(2), identity(3)

    # Control 1: Unobservable infinite orbit (z <= 1 + t with block rotation) MUST be rejected.
    expect_certificate_error(
        lambda: verify_negative_certificate(
            eye3, [(block, F(2))], [((F(0), F(0), F(1)), F(1))],
            ((F(0), F(0), F(0)), (F(1), F(0), F(0)), F(1, 2), F(1), 3, (), (0, 0, 0, 0)),
        ),
        "observable cyclic span of p* is trivial",
    )

    # Control 2: Non-expanding system (r1 = 1, r2 = 2) rejected directly by verify_negative_certificate.
    expect_certificate_error(
        lambda: verify_negative_certificate(
            eye2, [(rot, F(1)), (eye2, F(2))], [((F(1), F(0)), F(1))],
            ((F(0), F(0)), (F(1), F(0)), F(1, 2), F(1), 3, (), (0, 0, 0, 0)),
        ),
        "strictly expanding",
    )

    # Control 3: Corrupted negative certificates on 2D x <= 1 + t (and 4D tight guard).
    g2d = [((F(1), F(0)), F(1))]
    valid_2d = ((F(0), F(0)), (F(1), F(0)), F(1), F(1), 3, (), (0, 0, 0, 0))
    verify_negative_certificate(eye2, [(rot, F(2))], g2d, valid_2d)

    # 3a. Non-fixed q
    expect_certificate_error(
        lambda: verify_negative_certificate(eye2, [(rot, F(2))], g2d, ((F(1, 2), F(0)), *valid_2d[1:])),
        "not fixed",
    )
    # 3b. Excessive delta violating Cauchy-Schwarz margin
    expect_certificate_error(
        lambda: verify_negative_certificate(eye2, [(rot, F(2))], g2d, (valid_2d[0], valid_2d[1], F(2), *valid_2d[3:])),
        "Cauchy-Schwarz",
    )
    # 3c. Violated guard at (q, lam)
    expect_certificate_error(
        lambda: verify_negative_certificate(
            eye3, [(block, F(2))], [((F(1), F(0), F(1)), F(1))],
            ((F(0), F(0), F(2)), (F(1), F(0), F(0)), F(1, 2), F(1), 3, (), (0, 0, 0, 0)),
        ),
        "guard violated",
    )
    # 3d. Perturbation v not orthogonal to tight guard cyclic span
    both = ((*rot[0], F(0), F(0)), (*rot[1], F(0), F(0)), (F(0), F(0), *rot[0]), (F(0), F(0), *rot[1]))
    expect_certificate_error(
        lambda: verify_negative_certificate(
            identity(4), [(both, F(2))],
            [((F(1), F(0), F(0), F(0)), F(0)), ((F(0), F(0), F(1), F(0)), F(1))],
            ((F(0), F(0), F(0), F(0)), (F(1), F(0), F(1), F(0)), F(1, 2), F(1), 3, (), (0, 0, 0, 0)),
        ),
        "not orthogonal to tight guard cyclic span",
    )
    # 3e. Composite odd modulus l = 9 and l = 15, even l = 2, non-coprime l = 5
    for bad_l, msg in ((9, "odd prime"), (15, "odd prime"), (2, "odd prime"), (5, "divides matrix")):
        expect_certificate_error(
            lambda l=bad_l: verify_negative_certificate(
                eye2, [(rot, F(2))], g2d, (*valid_2d[:4], l, valid_2d[5], valid_2d[6])
            ),
            msg,
        )
    # 3f. Finite-order matrix (quarter turn: rot90^4 == I) -> equal matrices rejected
    expect_certificate_error(
        lambda: verify_negative_certificate(
            eye2, [(rot90, F(2))], g2d, ((F(0), F(0)), (F(1), F(0)), F(1), F(1), 3, (), (0, 0, 0, 0))
        ),
        "equal",
    )
    # 3g. Mismatched residue mod prime
    expect_certificate_error(
        lambda: verify_negative_certificate(
            eye2, [(rot, F(2))], g2d, (*valid_2d[:5], (), (0,))
        ),
        "not congruent",
    )

    # Control 4: Corrupted no-sign certificates (non-fixed p0, boundary b_i p0 = c_i).
    expect_certificate_error(
        lambda: verify_no_sign_certificate(eye2, [(rot, F(2))], g2d, (F(1, 2), F(0))),
        "not fixed",
    )
    expect_certificate_error(
        lambda: verify_no_sign_certificate(eye2, [(eye2, F(2))], g2d, (F(1), F(0))),
        "not strictly satisfied",
    )

    # Control 5: Perturbed, circular, negative-index, and invalid-kind five-layer Farkas certificates rejected.
    good_sign = [("B", 0, 5), ("A", 1, 1), ("B", 1, 1), ("A", 2, 5)]
    good_a5 = [("A", 1, 75), ("B", 1, 135), ("B", 2, 43), ("A", 4, 243)]
    good_b5 = [("B", 0, 3300), ("A", 2, 2931), ("B", 3, 768), ("A", 4, 317)]
    expect_certificate_error(
        lambda: check_five_layer_identities([("B", 0, 4), ("A", 1, 1), ("B", 1, 1), ("A", 2, 5)], good_a5, good_b5),
        "sign identity failed",
    )
    # Scaling sign weights by 2 yields -58t rather than the pinned -29t and must be rejected.
    expect_certificate_error(
        lambda: check_five_layer_identities([(k, d, 2 * w) for k, d, w in good_sign], good_a5, good_b5),
        "sign identity failed",
    )
    expect_certificate_error(
        lambda: check_five_layer_identities(good_sign, [("A", 1, 74), ("B", 1, 135), ("B", 2, 43), ("A", 4, 243)], good_b5),
        "A_5 closure identity failed",
    )
    expect_certificate_error(
        lambda: check_five_layer_identities(good_sign, good_a5, [("B", 0, 3299), ("A", 2, 2931), ("B", 3, 768), ("A", 4, 317)]),
        "B_5 closure identity failed",
    )
    expect_certificate_error(
        lambda: check_five_layer_identities(good_sign, [("A", 5, 140)], good_b5),
        "outside allowed range 0..4",
    )
    expect_certificate_error(
        lambda: check_five_layer_identities(good_sign, good_a5, [("B", 5, 820)]),
        "outside allowed range 0..4",
    )
    expect_certificate_error(
        lambda: check_five_layer_identities(good_sign, [("A", -1, 140)], good_b5),
        "outside allowed range 0..4",
    )
    expect_certificate_error(
        lambda: check_five_layer_identities([("C", 0, 5)], good_a5, good_b5),
        "invalid row kind",
    )

    # Control 6: Plane-only floor-1 mutated weight and sub-threshold floor tau < 704/14911 rejected.
    expect_certificate_error(
        lambda: check_plane_floor_certificate(F(25, 14), F(428, 350), F(1)),
        "normal identity failed",
    )
    for bad_tau in (F(0), F(1, 30)):
        expect_certificate_error(
            lambda t0=bad_tau: check_plane_floor_certificate(F(25, 14), F(429, 350), t0),
            "floor intercept inequality failed",
        )

    # Control 7: Exact layer bound on 5-layer system: max_layers=5 certifies positive; max_layers=4 and 3 return undecided.
    five_guards = [((F(1), F(0), F(1)), F(1)), ((F(0), F(1), F(-1)), F(-1))]
    res_exact5 = certify_system(eye3, [(block, F(2))], five_guards, max_layers=5)
    assert res_exact5["existence"][0] == "certified_positive" and res_exact5["existence_depth"] == 5
    assert res_exact5["sign"][0] == "certified_positive" and res_exact5["sign_depth"] == 3
    assert res_exact5["raw_stabilization"][0] == "certified_positive"
    for tight_cap in (3, 4):
        res_capped = certify_system(eye3, [(block, F(2))], five_guards, max_layers=tight_cap)
        assert res_capped["existence"][0] == "undecided"
        assert res_capped["sign"][0] == "certified_positive"
        assert res_capped["raw_stabilization"][0] == "undecided"

    # Control 8: Non-isometric field outside certified class yields undecided, and is rejected by verifier.
    shear = ((F(1), F(1)), (F(0), F(1)))
    res_shear = certify_system(eye2, [(shear, F(2))], g2d)
    assert res_shear["regime"] == "outside_class"
    assert res_shear["existence"][0] == "undecided"
    expect_certificate_error(
        lambda: verify_negative_certificate(eye2, [(shear, F(2))], g2d, valid_2d),
        "does not preserve supplied quadratic metric",
    )

    # Control 9: Review 63 finite-domain controls (dropped zero-slope row; dropped empty-word row in all-reset).
    b, maps, rates, factored, _, _ = observable(eye2, [(rot90, 0), (rot90, F(1, 2))], [((F(1), F(0)), F(2))])
    basis, rows = SIGNED["finite_domain"](b, maps, rates, factored)
    no_zero_rows = {row for row in rows if row[1] != 0}
    expect_certificate_error(
        lambda: verify_finite_domain_inductive(basis, no_zero_rows, maps, rates, factored),
        "not inductive",
    )

    b_r, maps_r, rates_r, factored_r, _, _ = observable(eye2, [(rot90, 0)], [((F(1), F(0)), F(2))])
    basis_r, rows_r = SIGNED["finite_domain"](b_r, maps_r, rates_r, factored_r)
    no_empty_word = {row for row in rows_r if row[1] != 1}
    expect_certificate_error(
        lambda: verify_finite_domain_inductive(basis_r, no_empty_word, maps_r, rates_r, factored_r),
        "do not imply written guard",
    )

    # Control 10: Unequal-gain collision in raw unfolding (Q = I_5, cyclic shift P of order 5,
    # guard x_0 <= 1 + t, fields P^j with gains 16, 2, 2, 16, 16). Min-gain-only deduplication
    # would falsely report raw_depth=4, whereas retaining both (r_lo, r_hi) endpoints keeps raw_depth=None
    # because x = 0, t = -16^-3 passes depths 0..3 and violates the 4-fold identity field (gain 16^4).
    p5 = tuple(tuple(F(j == (i + 1) % 5) for j in range(5)) for i in range(5))
    eye5 = identity(5)
    fields5 = [(mat_pow(p5, j), F(r)) for j, r in enumerate((16, 2, 2, 16, 16))]
    guard5 = [((F(1), F(0), F(0), F(0), F(0)), F(1))]
    bnd5 = bounded_unfolding_check(eye5, fields5, guard5, max_layers=6)
    assert bnd5["existence"][0] == "certified_positive"
    assert bnd5["raw_depth"] is None, f"expected raw_depth=None, got {bnd5['raw_depth']}"
    assert bnd5["raw_stabilization"][0] == "undecided"
    res5 = certify_system(eye5, fields5, guard5, max_layers=6)
    assert res5["existence"][0] == "certified_positive"
    assert res5["sign"][0] == "certified_negative"
    assert res5["raw_stabilization"][0] == "certified_negative"
    # Direct arithmetic check of x = 0, t = -16^-3 against depths 0..3 and the 4-fold identity field.
    t_break = -F(1, 16 ** 3)
    assert F(0) <= F(1) + F(16 ** 3) * t_break  # worst depth-3 gain 16^3 still passes
    assert F(0) > F(1) + F(16 ** 4) * t_break   # depth-4 gain 16^4 fails (-15 < 0)


def main():
    grid_total, grid_counts = verify_rate_grid_exhaustiveness()
    regime_cases = verify_review63_gain_regimes()
    verify_neutral_saturation_transfer()

    check_five_layer_identities(
        [("B", 0, 5), ("A", 1, 1), ("B", 1, 1), ("A", 2, 5)],
        [("A", 1, 75), ("B", 1, 135), ("B", 2, 43), ("A", 4, 243)],
        [("B", 0, 3300), ("A", 2, 2931), ("B", 3, 768), ("A", 4, 317)],
    )
    threshold = check_plane_floor_certificate(F(25, 14), F(429, 350), F(1))
    assert threshold == F(704, 14911)

    widened = verify_widened_floor_sweep()
    verify_featured_negative_and_breaker()
    p0, n0, p1, n1 = verify_four_quadrants_and_45_suite()
    verify_negative_controls()

    print(
        f"Rate grid: {grid_total} tuples across {len(grid_counts)} disjoint regimes; "
        f"{regime_cases} Review 63 finite-domain/edge cases verified inductive with positive-word reachability."
    )
    print(
        "Five-layer exact Farkas identities, tau-scaled depth-4 witnesses, 2D floor-1 6-layer certificate "
        f"(sharp threshold t >= {threshold}), widened floor sweep "
        f"({', '.join(f'tau={t}:{d}L' for t, (d, _, _) in widened.items())}), and depth-25 breaker verified."
    )
    print(
        f"45-system two-guard suite: no-floor ({p0} positive, {n0} certified negative; {n0} undecided under bounded-only); "
        f"floor-1 ({p1} positive, {n1} certified negative). All negative controls rejected."
    )


if __name__ == "__main__":
    main()

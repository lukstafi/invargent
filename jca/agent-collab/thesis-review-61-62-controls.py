"""Separate coefficient-range failures, undecided checks, timeouts, and refutations
for thesis reviews 61 and 62.

Closed diagnostic classification boundary (fail-closed):
- ``accepted``: compiler exit status 0 and a generated ``.gadti`` file.
- ``out_of_range``: non-zero exit whose output contains
  ``Numeric inference exceeded the source coefficient range``.
- ``timed_out``: non-zero exit whose output contains both
  ``Checker: [undecided]`` and ``[the solver timed out:``.
- ``subprocess_timed_out``: subprocess wall-clock expiration (accepted only on
  explicit ``allow_subprocess_timeout=True`` calls under
  ``--include-inference-timeout``; raises ``AssertionError`` elsewhere so a
  stalled compiler cannot masquerade as a solver timeout).
- ``undecided``: non-zero exit whose output contains ``Checker: [undecided]``
  without ``[the solver timed out:`` (for example Z3 ``rlimit`` cancellation).
- ``budget_exhausted``: non-zero exit whose output contains any
  ``Perhaps increase the <flag> parameter`` hint from ``BUDGET_HINT_FLAGS``
  (following ``bench/evaluate.py``'s ``extract_budget_hints`` convention; an
  unrecognised ``Perhaps increase`` line raises ``AssertionError``). Checked
  before ``refuted`` so numeric step/candidate/backtracking exhaustion never
  masquerades as a refutation.
- ``dead_code``: non-zero exit whose output contains
  ``To allow unreachable branches, try -allow_dead_code.`` (checked before
  ``refuted``).
- ``refuted``: non-zero exit containing
  ``No answer in num: numerical abduction failed``,
  ``is a contract, and the inferred type needs more:``, or
  ``Contradiction in ``, with none of ``out_of_range``, ``Checker: [undecided]``,
  ``budget_exhausted``, or ``dead_code`` present. Note that ``refuted`` records
  compiler search/contract failure without a budget, range, dead-code, or
  checker-undecided limit; mathematical impossibility is established separately
  by exact arithmetic, ``decide``, or Z3.
- ``value_restriction``: non-zero exit whose output contains
  ``is not a value, so its type cannot be generalized over``.
Any other compiler output raises ``AssertionError`` instead of falling into a
catch-all rejection bucket.
"""
import replay_support
replay_support.guard(__name__, __file__, revision="0af1b2d", compiler="--compiler")
import argparse
from fractions import Fraction as F
from pathlib import Path
import re
import runpy
import subprocess
from tempfile import TemporaryDirectory

import z3

HERE = Path(__file__).resolve().parent
R59 = runpy.run_path(str(HERE / "thesis-review-59.py"))
R61 = runpy.run_path(str(HERE / "thesis-review-61.py"))
R62 = runpy.run_path(str(HERE / "thesis-review-62.py"))

# Signed 63-bit OCaml int bounds on 64-bit platforms.
MAX_INT = (1 << 62) - 1           # 4611686018427387903
MIN_INT = -(1 << 62)              # -4611686018427387904
IN_RANGE_HALF = (1 << 61) - 1     # 2305843009213693951; 2 * IN_RANGE_HALF = MAX_INT - 1
CROSS_HALF = 1 << 61              # 2305843009213693952; 2 * CROSS_HALF = -MIN_INT = MAX_INT + 1

# Review 62 original non-Euclidean rotation preserving Q = diag(1, 2) and its
# smaller-denominator generator O3 in the same group SO(Q, Q): -O3^2 = O9^{-1}.
Q_WEIGHT = F(2)
O9_MAT = ((F(7, 9), F(-8, 9)), (F(4, 9), F(7, 9)))
O9_RATE = F(65, 64)
O9_FIELD = (F(7, 9), F(-8, 9), F(4, 9), F(7, 9), O9_RATE)
O9_RADIUS = F(51, 25)
O9_SAFE = (F(-51, 25), F(0), F(1))
O9_WRONG = (F(289, 675), F(-952, 675), F(1))

O3_MAT = ((F(1, 3), F(-4, 3)), (F(2, 3), F(1, 3)))
O3_RATE = F(5, 4)
O3_FIELD = (F(1, 3), F(-4, 3), F(2, 3), F(1, 3), O3_RATE)
O3_RADIUS = F(21, 8)
O3_SAFE = (F(-21, 8), F(0), F(1))
O3_RAY_SLOPE = F(-13, 8)
O3_NEAR_RADIUS = F(81, 32)
O3_NEAR_SAFE = (F(-63, 32), F(-9, 8), F(1))
O3_WRONG = (F(-49, 24), F(-7, 6), F(1))

DEFAULT_CHECK_FLAGS = ("-check_timeout", "60000")
# Closed allowlist matching src/InvarGenT.ml:555-577 and bench/evaluate.py.
BUDGET_HINT_FLAGS = (
    "-term_abduction_timeout",
    "-term_abduction_fail",
    "-num_abduction_timeout",
    "-num_abduction_candidates",
    "-num_search_rows",
    "-guard_abduction_work",
    "-num_abduction_fail",
    "-iterations_timeout",
)
BUDGET_HINT_LINE = re.compile(
    r"^Perhaps increase the (-[a-z][a-z0-9_]*) parameter"
    r"(?:\.| or try one of the options: .*\.)$"
)
DEAD_CODE_HINT = "To allow unreachable branches, try -allow_dead_code."
OUTCOME_CLASSES = (
    "accepted",
    "refuted",
    "undecided",
    "out_of_range",
    "timed_out",
    "subprocess_timed_out",
    "budget_exhausted",
    "dead_code",
    "value_restriction",
)


def extract_budget_hints(output):
    """Fail-closed extraction of `Perhaps increase` budget hints (cf. bench/evaluate.py)."""
    hints = []
    seen = set()
    for raw_line in output.splitlines():
        line = raw_line.strip()
        if not line.startswith("Perhaps increase"):
            continue
        m = BUDGET_HINT_LINE.match(line)
        if not m:
            raise AssertionError(f"Unrecognised budget hint line: {line!r}")
        flag = m.group(1)
        if flag not in BUDGET_HINT_FLAGS:
            raise AssertionError(f"Unknown budget hint flag {flag!r} in line: {line!r}")
        if flag not in seen:
            seen.add(flag)
            hints.append(flag)
    return hints


def classify(returncode, output, has_gadti):
    """Classify compiler output using the closed boundary above."""
    if returncode == 0:
        if not has_gadti:
            raise AssertionError(f"Exit 0 without .gadti output: {output!r}")
        return "accepted"
    if "Numeric inference exceeded the source coefficient range" in output:
        return "out_of_range"
    if "Checker: [undecided]" in output:
        if "[the solver timed out:" in output:
            return "timed_out"
        return "undecided"
    if extract_budget_hints(output):
        return "budget_exhausted"
    if DEAD_CODE_HINT in output:
        return "dead_code"
    if "is not a value, so its type cannot be generalized over" in output:
        return "value_restriction"
    if (
        "No answer in num: numerical abduction failed" in output
        or "is a contract, and the inferred type needs more:" in output
        or "Contradiction in " in output
    ):
        return "refuted"
    raise AssertionError(
        f"Unclassified compiler exit {returncode}: {output[:400]!r}"
    )


def _neg_mat(m):
    return tuple(tuple(-x for x in row) for row in m)


def _mat_trace(m):
    return sum(m[i][i] for i in range(len(m)))


def _eval_orbit(mat, rate, point, steps):
    x, y, t = point
    out = []
    for _ in range(steps):
        out.append((x, y, t))
        nx = mat[0][0] * x + mat[0][1] * y
        ny = mat[1][0] * x + mat[1][1] * y
        x, y, t = nx, ny, rate * t
    return out


def verify_overflow_arithmetic():
    """Exact arithmetic check for the Review 61 signed-int scaling controls."""
    assert 2 * IN_RANGE_HALF == MAX_INT - 1 <= MAX_INT
    assert -2 * IN_RANGE_HALF >= MIN_INT
    assert 2 * CROSS_HALF == -MIN_INT == MAX_INT + 1 > MAX_INT
    assert -2 * CROSS_HALF == MIN_INT
    assert -2 * CROSS_HALF - 2 < MIN_INT
    assert 2 * MAX_INT > MAX_INT and -2 * MAX_INT < MIN_INT
    scale_ratio = F(IN_RANGE_HALF, MAX_INT)
    assert 0 < scale_ratio < 1
    assert 2 * IN_RANGE_HALF != -2 and 2 * MAX_INT != -2


def verify_o3_geometry():
    """Verify that O3 preserves Q = diag(1, 2), infinite order, and horizon N = 3."""
    Q = ((F(1), F(0)), (F(0), Q_WEIGHT))
    mm, tr, inv = R62["mm"], R62["transpose"], R62["inverse"]
    det = R62["determinant"]

    for mat in (O9_MAT, O3_MAT):
        assert mm(tr(mat), mm(Q, mat)) == Q
        assert det(mat) == 1
        # A finite-order matrix in GL_2(Q) has integer trace in {-2,-1,0,1,2}.
        assert _mat_trace(mat).denominator != 1

    # O3 is an exact smaller-denominator generator in the same group: -O3^2 = O9^{-1}.
    assert _neg_mat(mm(O3_MAT, O3_MAT)) == inv(O9_MAT)

    # Both pairs satisfy 1 + r^2 < a < 1 + r^3 (exact horizon N = 3).
    for label, mat, rate, field, radius, safe_pt, wrong_pt in (
        ("O9", O9_MAT, O9_RATE, O9_FIELD, O9_RADIUS, O9_SAFE, O9_WRONG),
        ("O3", O3_MAT, O3_RATE, O3_FIELD, O3_RADIUS, O3_SAFE, O3_WRONG),
    ):
        assert 1 + rate**2 < radius < 1 + rate**3, label
        # Safe point has radius `radius` and passes guards 0, 1, 2.
        assert safe_pt[0]**2 + Q_WEIGHT * safe_pt[1]**2 == radius**2
        orb_ok = _eval_orbit(mat, rate, safe_pt, 4)
        assert all(x <= 1 + t for x, _, t in orb_ok), label
        plan = R61["plan_folds"]([safe_pt], [], Q_WEIGHT, [field])
        assert plan is not None and plan[0] == 3, (label, plan)
        assert R62["decide"](Q, [(mat, rate)], [((1, 0), 1)], [(safe_pt[:2], safe_pt[2])]) == ("typable", None)

        # Wrong point is O^{-2}(radius, 0): same radius, passes guards 0 & 1, fails guard 2.
        inv2 = mm(inv(mat), inv(mat))
        expected_wrong = R62["mv"](inv2, (radius, F(0)))
        assert wrong_pt[:2] == expected_wrong, (label, wrong_pt, expected_wrong)
        assert wrong_pt[0]**2 + Q_WEIGHT * wrong_pt[1]**2 == radius**2
        orb_bad = _eval_orbit(mat, rate, wrong_pt, 3)
        assert orb_bad[0][0] <= 1 + orb_bad[0][2], (label, orb_bad[0])
        assert orb_bad[1][0] <= 1 + orb_bad[1][2], (label, orb_bad[1])
        assert orb_bad[2][0] > 1 + orb_bad[2][2], (label, orb_bad[2])
        assert R61["plan_folds"]([wrong_pt], [], Q_WEIGHT, [field]) is None
        assert R62["decide"](Q, [(mat, rate)], [((1, 0), 1)], [(wrong_pt[:2], wrong_pt[2])]) == ("guard failure", (0, 0))

    # O3 symbolic ray also exceeds r^2 and needs horizon N = 3.
    assert O3_RATE**2 < abs(O3_RAY_SLOPE) < O3_RATE**3
    plan_ray = R61["plan_folds"]([O3_SAFE], [(O3_RAY_SLOPE, F(0), F(1))], Q_WEIGHT, [O3_FIELD])
    assert plan_ray is not None and plan_ray[0] == 3
    assert R62["decide"](
        Q, [(O3_MAT, O3_RATE)], [((1, 0), 1)],
        [(O3_SAFE[:2], O3_SAFE[2])], [((O3_RAY_SLOPE, F(0)), F(1))]
    ) == ("typable", None)

    # O3 near-miss point lies on wrong's exact ray, shrunk to radius 81/32 in (1+r, 1+r^2).
    inv2_o3 = mm(inv(O3_MAT), inv(O3_MAT))
    assert O3_NEAR_SAFE[:2] == R62["mv"](inv2_o3, (O3_NEAR_RADIUS, F(0)))
    assert 1 + O3_RATE < O3_NEAR_RADIUS < 1 + O3_RATE**2
    plan_near = R61["plan_folds"]([O3_NEAR_SAFE], [], Q_WEIGHT, [O3_FIELD])
    assert plan_near is not None and plan_near[0] == 2
    assert R62["decide"](Q, [(O3_MAT, O3_RATE)], [((1, 0), 1)], [(O3_NEAR_SAFE[:2], O3_NEAR_SAFE[2])]) == ("typable", None)

    # Exact normalized pulled-back guard recurrence matching -trace_answers:
    # normalizing the z-coefficient to 1 divides by r at each pass, so the
    # pulled-back (x, y) row is (O^T / r)^(k-1) (1, 0).
    # For O9 (denom 9, r = 65/64), pass k has x-denominator 585^(k-1):
    # pass 7 has 585^6 = 40,080,690,652,640,625 <= MAX_INT (fits),
    # pass 8 has 585^7 = 23,447,204,031,794,765,625 > MAX_INT (first crossing).
    ax, ay = F(1), F(0)
    for pass_num in range(1, 9):
        assert ax.denominator == 585 ** (pass_num - 1), (pass_num, ax)
        if pass_num <= 7:
            assert ax.denominator <= MAX_INT and ay.denominator <= MAX_INT
        else:
            assert ax.denominator > MAX_INT
        ax, ay = (
            (O9_MAT[0][0] * ax + O9_MAT[1][0] * ay) / O9_RATE,
            (O9_MAT[0][1] * ax + O9_MAT[1][1] * ay) / O9_RATE,
        )
    # For O3 (denom 3, r = 5/4), normalizing by 5/4 gives denominators dividing 15^(k-1).
    bx, by = F(1), F(0)
    for pass_num in range(1, 10):
        assert bx.denominator <= 15 ** (pass_num - 1) and by.denominator <= 15 ** (pass_num - 1)
        assert bx.denominator <= MAX_INT and by.denominator <= MAX_INT
        bx, by = (
            (O3_MAT[0][0] * bx + O3_MAT[1][0] * by) / O3_RATE,
            (O3_MAT[0][1] * bx + O3_MAT[1][1] * by) / O3_RATE,
        )


def verify_n2_depth4_infeasible():
    """Exact nonnegative linear combination proving n=2 written depth 4 fails at (2, 0, 1).

    At (x, y, z) = (2, 0, 1) with rotation (15/17, 8/17), the written certificate
    imposes X0 >= 30/17, Y0 >= 16/17, X_j = c_j X_{j-1} + s_j Y_{j-1}, and
    Y_j >= |c_j Y_{j-1} - s_j X_{j-1}|. Choosing the lower bound
    Y_j >= s_j X_{j-1} - c_j Y_{j-1} for j = 1, 2, 3 and the opposite bound
    Y_4 >= c_4 Y_3 - s_4 X_3 at j = 4 yields a linear lower bound on X_4 + Y_4/16
    with strictly positive multipliers on every lower-bound slack (excluding
    relaxed openings as well as tight ones) and constant term
    3869581/1931098 > 2049/1024 = 1 + 1025/1024.
    """
    (c0, s0), rate2, _ = R59["family"](2)
    assert (c0, s0) == (F(15, 17), F(8, 17)) and rate2 == F(1025, 1024)

    def lin_comb(lhs, rhs, sl=F(1), sr=F(1)):
        return {k: lhs.get(k, F(0)) * sl + rhs.get(k, F(0)) * sr for k in set(lhs) | set(rhs)}

    x_form = {"const": 2 * c0, "e0_x": F(1)}
    y_form = {"const": 2 * s0, "e0_y": F(1)}
    for j, sign in ((1, 1), (2, 1), (3, 1), (4, -1)):
        a = F(1, 2**j)
        cj, sj = (1 - a * a) / (1 + a * a), 2 * a / (1 + a * a)
        nx = lin_comb(x_form, y_form, cj, sj)
        if sign == 1:
            ny = lin_comb(lin_comb(x_form, y_form, sj, -cj), {f"e{j}": F(1)})
        else:
            ny = lin_comb(lin_comb(y_form, x_form, cj, -sj), {f"e{j}": F(1)})
        x_form, y_form = nx, ny

    cap_form = lin_comb(x_form, y_form, F(1), F(1, 16))
    for k, coeff in cap_form.items():
        if k != "const":
            assert coeff > 0, (k, coeff)
    assert cap_form["const"] == F(3869581, 1931098)
    assert cap_form["const"] > 1 + rate2


def verify_folded_family_algebra():
    """Verify exact rational hypotheses of FoldedCycle (thesis-review-61.lean) for n=2..18."""
    verify_n2_depth4_infeasible()
    _, rate2, depth2 = R59["family"](2)
    assert depth2 == 5
    assert F(1, 2 * 4**5) <= rate2 - 1

    for n in (2, 3, 4, 8, 12, 18):
        (c_rot, s_rot), rate, depth = R59["family"](n)
        assert c_rot * c_rot + s_rot * s_rot == 1
        assert rate > 1
        # Check every fold stage satisfies FoldedCycle.tight_length / propagate_wedge / cap_bounds.
        prev_slope = None
        for j in range(1, depth + 1):
            a = F(1, 2**j)
            cj, sj = (1 - a * a) / (1 + a * a), 2 * a / (1 + a * a)
            assert cj > 0 and sj > 0 and cj * cj + sj * sj == 1
            if prev_slope is None:
                # Quadrant fold: c_1^2 <= s_1^2 for D=1, a_1=1/2 -> 9/25 <= 16/25.
                assert cj * cj <= sj * sj
            else:
                assert prev_slope * (cj * cj - sj * sj) <= 2 * cj * sj
            prev_slope = sj / cj
        # Terminal cap with a = 2^{-depth} and D = 1: (1 - a^2) * prev_slope <= 2*a.
        a_m = F(1, 2**depth)
        assert (1 - a_m * a_m) * prev_slope <= 2 * a_m
        # Overhead bound: (1 + delta)^2 >= 1 + a_m^2 with delta = 4^{-depth} / 2.
        delta = F(1, 2 * 4**depth)
        assert (1 + delta) ** 2 >= 1 + a_m * a_m
        # Child closure for the written 1-cap certificate (z >= 1, R <= 1 + r*z):
        # (1 + delta)*(1 + r*z) <= 1 + r^2*z holds on z >= 1 when delta*(1 + r) <= r*(r - 1),
        # and at z = 1, 2*(1 + delta) <= 1 + r is satisfied because 2*delta <= r - 1.
        assert 2 * delta <= rate - 1
        assert delta * (1 + rate) <= rate * (rate - 1)
        # Inferred 2-cap certificate planned by plan_folds for caller (2, 0, 1).
        plan = R61["plan_folds"]([(2, 0, 1)], [], 1, [(c_rot, -s_rot, s_rot, c_rot, rate)])
        assert plan is not None
        horizon, inf_depth, H, _ = plan
        assert horizon == 1
        d_inf = F(1, 2 * 4**inf_depth)
        # Exact FoldedCycle.child_caps and FoldedCycle.caller_caps hypotheses with h = 2:
        assert d_inf <= rate - 1
        assert d_inf * H <= rate * (rate - 1)
        assert (1 + d_inf) * 2 <= H
        assert d_inf * 2 <= rate - 1


def verify_o3_export_with_z3(sch_text):
    """Independently verify the exported O3 folded scheme on guard, step, safe ray, and wrong."""
    pub, rows = R61["scheme"](sch_text)
    env = {v: z3.Real(v) for _, row in rows for v in row if v is not None}
    parent = R61["constraints"](rows, env)
    x, y, t = (env[v] for v in pub)

    def admit(pt):
        return R61["constraints"](rows, R61["tight"](rows, dict(zip(pub, pt))))

    z, check = R61["z"], R61["check"]
    a, b, c, d, r = O3_FIELD
    # Guard holds everywhere in the exported parent domain.
    check(z3.unsat, parent, x > 1 + t)
    # Inductive step: every parent opens the rotated child via tight witnesses.
    check(z3.unsat, parent, z3.Not(admit((z(a) * x + z(b) * y, z(c) * x + z(d) * y, z(r) * t))))
    # Safe point (-21/8, 0, 1) and full symbolic ray (-13/8 s, 0, s + 1) for s >= 0 open.
    check(z3.unsat, z3.Not(admit((z(O3_SAFE[0]), z(O3_SAFE[1]), z(O3_SAFE[2])))))
    s = z3.Real("ray_s")
    check(z3.unsat, s >= 0, z3.Not(admit((z(O3_RAY_SLOPE) * s, z(0), s + 1))))
    # Unsafe point O3_WRONG cannot open the exported domain for ANY private witness values.
    check(z3.unsat, parent, x == z(O3_WRONG[0]), y == z(O3_WRONG[1]), t == z(O3_WRONG[2]))
    # Exact size of the inferred 3-guard, 2-fold scheme: 6 private indices, 19 inequalities.
    assert len(env) - len(pub) == 6
    assert sum(2 if op == "=" else 1 for op, _ in rows) == 19


def verify_exported_folded_scheme(
    sch_text, field_cs, rate, caller=(F(2), F(0), F(1)), *, variant="inferred"
):
    """Verify every row of an exported unit-weight folded scheme against FoldedCycle hypotheses.

    Supports both:
    - ``variant="inferred"`` (unannotated and re-entry exports): ``0 <= z``,
      unrotated initial bounds ``|x| <= x0, |y| <= y0``, and two terminal caps
      (``<= H*z`` and ``<= 1 + rate*z``).
    - ``variant="written"`` (thesis-review-59.py ``fixed=True`` exports):
      ``1 <= z``, rotated initial bounds ``|c*x - s*y| <= x0, |s*x + c*y| <= y0``,
      and one terminal cap (``<= 1 + rate*z``).
    """
    assert variant in ("inferred", "written"), variant
    pub, rows = R61["scheme"](sch_text)
    assert len(pub) == 3
    px, py, pz = pub
    eqs = [row for op, row in rows if op == "="]
    leqs = [row for op, row in rows if op == "≤"]
    depth = len(eqs)
    assert depth >= 1
    c_rot, s_rot = field_cs
    assert c_rot * c_rot + s_rot * s_rot == 1

    # Track exact row multiset so zero rows go unaccounted for.
    remaining_leqs = list(leqs)

    def pop_leq_matching(target):
        """Remove one inequality row that is a positive rational multiple of target."""
        key_var = next(iter(target))
        for idx, row in enumerate(remaining_leqs):
            if set(row) != set(target):
                continue
            factor = row[key_var] / target[key_var]
            if factor > 0 and all(row[k] == target[k] * factor for k in target):
                remaining_leqs.pop(idx)
                return
        raise AssertionError(f"Expected inequality matching {target} not found in {remaining_leqs}")

    # 1. Public guard x <= 1 + z and slack lower bound (0 <= z or 1 <= z).
    pop_leq_matching({px: F(1), pz: F(-1), None: F(-1)})
    if variant == "inferred":
        pop_leq_matching({pz: F(-1)})
    else:
        pop_leq_matching({pz: F(-1), None: F(1)})

    # 2. Initial absolute-value bounds on fresh private vars.
    def find_abs_var_linear(lin_coeffs):
        """Find a fresh private var v with |sum(lin_coeffs)| <= v and remove both rows."""
        expected_pub = set(lin_coeffs)
        candidates = []
        for row in remaining_leqs:
            if None in row or len(row) != len(expected_pub) + 1:
                continue
            extras = set(row) - expected_pub
            if len(extras) != 1:
                continue
            cand = next(iter(extras))
            if cand not in pub and row[cand] < 0:
                candidates.append(cand)
        for cand in sorted(set(candidates)):
            pos = dict(lin_coeffs)
            pos[cand] = F(-1)
            neg = {k: -v for k, v in lin_coeffs.items()}
            neg[cand] = F(-1)
            saved = list(remaining_leqs)
            try:
                pop_leq_matching(pos)
                pop_leq_matching(neg)
                return cand
            except AssertionError:
                remaining_leqs[:] = saved
        raise AssertionError(f"Missing initial abs pair for {lin_coeffs}")

    seen_priv = set()
    if variant == "inferred":
        cur_x = find_abs_var_linear({px: F(1)})
        cur_y = find_abs_var_linear({py: F(1)})
    else:
        cur_x = find_abs_var_linear({px: c_rot, py: -s_rot})
        cur_y = find_abs_var_linear({px: s_rot, py: c_rot})
    assert cur_x != cur_y
    seen_priv.update((cur_x, cur_y))

    # 3. Walk the fold chain stage by stage, checking exact coefficients, fresh vars,
    #    both abs inequalities, and FoldedCycle wedge propagation.
    remaining_eqs = list(eqs)
    prev_slope = None
    for j in range(1, depth + 1):
        a = F(1, 2**j)
        cj, sj = (1 - a * a) / (1 + a * a), 2 * a / (1 + a * a)
        assert cj > 0 and sj > 0 and cj * cj + sj * sj == 1
        # Find the unique equation relating cur_x, cur_y to a fresh next_x.
        matched = None
        for idx, row in enumerate(remaining_eqs):
            if cur_x in row and cur_y in row and len(row) == 3 and None not in row:
                next_x = next(v for v in row if v not in (cur_x, cur_y))
                scale = row[next_x]
                if -row[cur_x] / scale == cj and -row[cur_y] / scale == sj:
                    matched = (idx, next_x)
                    break
        assert matched is not None, (j, cur_x, cur_y, remaining_eqs)
        idx, next_x = matched
        remaining_eqs.pop(idx)
        assert next_x not in pub and next_x not in seen_priv
        seen_priv.add(next_x)

        # Find fresh next_y with |cj * cur_y - sj * cur_x| <= next_y.
        next_y = None
        for row in remaining_leqs:
            if cur_x in row and cur_y in row and len(row) == 3 and None not in row:
                cand = next(v for v in row if v not in (cur_x, cur_y))
                if cand not in pub and cand not in seen_priv and row[cand] < 0:
                    saved = list(remaining_leqs)
                    try:
                        pop_leq_matching({cur_y: cj, cur_x: -sj, cand: F(-1)})
                        pop_leq_matching({cur_y: -cj, cur_x: sj, cand: F(-1)})
                        next_y = cand
                        break
                    except AssertionError:
                        remaining_leqs[:] = saved
        assert next_y is not None, (j, cur_x, cur_y)
        seen_priv.add(next_y)

        if prev_slope is None:
            assert cj * cj <= sj * sj
        else:
            assert prev_slope * (cj * cj - sj * sj) <= 2 * cj * sj
        prev_slope = sj / cj
        cur_x, cur_y = next_x, next_y

    assert not remaining_eqs, remaining_eqs

    # 4. Terminal wedge c_m * cur_y <= s_m * cur_x (c_m y_m - s_m x_m <= 0).
    a_m = F(1, 2**depth)
    c_m, s_m = (1 - a_m * a_m) / (1 + a_m * a_m), 2 * a_m / (1 + a_m * a_m)
    pop_leq_matching({cur_y: c_m, cur_x: -s_m})
    assert (1 - a_m * a_m) * prev_slope <= 2 * a_m

    # 5. Terminal cap(s): exact variable sets and positive slopes.
    delta = F(1, 2 * 4**depth)
    cx, cy, ct = caller
    r2_caller = cx * cx + cy * cy
    assert len(seen_priv) == 2 * depth + 2

    if variant == "written":
        assert len(remaining_leqs) == 1, remaining_leqs
        row = remaining_leqs[0]
        assert set(row) == {cur_x, cur_y, pz, None}, row
        scale = row[cur_x]
        assert scale > 0 and row[cur_y] / scale == a_m
        future_L = -row[pz] / scale
        const = -row[None] / scale
        assert const == 1 and future_L == rate and future_L > 0
        # Exact closure for the 1-cap z >= 1 certificate:
        # (1 + delta) * (1 + r*z) <= 1 + r^2*z on z >= 1 iff delta*(1 + r) <= r*(r - 1),
        # and caller (2, 0, 1) opens under 1 + delta <= (1 + r) / 2.
        assert ct >= 1 and 1 + future_L * ct >= 0
        assert 2 * delta <= rate - 1
        assert delta * (1 + rate) <= rate * (rate - 1)
        assert (1 + delta) ** 2 * r2_caller <= (1 + future_L * ct) ** 2
        return depth, None, future_L

    assert len(remaining_leqs) == 2, remaining_leqs
    cone_H = None
    future_L = None
    for row in remaining_leqs:
        assert cur_x in row and cur_y in row and pz in row
        scale = row[cur_x]
        assert scale > 0 and row[cur_y] / scale == a_m
        z_slope = -row[pz] / scale
        const = -row.get(None, F(0)) / scale
        if const == 0:
            assert set(row) == {cur_x, cur_y, pz}, row
            cone_H = z_slope
        elif const == 1:
            assert set(row) == {cur_x, cur_y, pz, None}, row
            future_L = z_slope
        else:
            raise AssertionError(f"Unexpected cap constant {const} in {row}")
    assert cone_H is not None and future_L is not None, (cone_H, future_L)
    assert cone_H > 0 and future_L > 0, (cone_H, future_L)
    assert future_L == rate
    assert ct >= 0 and cone_H * ct >= 0 and 1 + future_L * ct >= 0
    # 6. Verify FoldedCycle.child_caps and FoldedCycle.caller_caps hypotheses.
    assert delta <= rate - 1
    assert delta * cone_H <= future_L * (rate - 1)
    assert (1 + delta) ** 2 * r2_caller <= (cone_H * ct) ** 2
    assert (1 + delta) ** 2 * r2_caller <= (1 + future_L * ct) ** 2
    return depth, cone_H, future_L


def run_compiler(exe, folder, source, extra_flags, *, ml=False, timeout=None,
                 allow_subprocess_timeout=False):
    """Run invargent on source and return (outcome, returncode, output, gadti, ml_text)."""
    p = Path(folder) / "prog.gadt"
    p.write_text(source, encoding="utf-8")
    p.with_suffix(".gadti").unlink(missing_ok=True)
    p.with_suffix(".ml").unlink(missing_ok=True)
    flags = ["-full_annot", "-overwrite_ml"] if ml else ["-no_ml"]
    cmd_flags = [*flags, *extra_flags]
    effective_timeout = (
        timeout
        if timeout is not None
        else replay_support.compiler_timeout(
            replay_support.BASE_COMPILER_TIMEOUT_S,
            cmd_flags,
            default_ms=replay_support.DEFAULT_CHECK_TIMEOUT_MS,
        )
    )
    try:
        res = subprocess.run(
            [str(exe), *cmd_flags, str(p)],
            text=True,
            capture_output=True,
            timeout=effective_timeout,
        )
    except subprocess.TimeoutExpired:
        if not allow_subprocess_timeout:
            raise AssertionError(
                f"Unexpected compiler subprocess timeout after {effective_timeout}s for flags {cmd_flags}"
            )
        return "subprocess_timed_out", -9, f"subprocess timed out after {effective_timeout}s", "", ""
    output = (res.stdout + res.stderr).strip()
    gadti_path = p.with_suffix(".gadti")
    ml_path = p.with_suffix(".ml")
    has_gadti = gadti_path.exists()
    gadti = gadti_path.read_text(encoding="utf-8") if has_gadti else ""
    ml_text = ml_path.read_text(encoding="utf-8") if ml and ml_path.exists() else ""
    if ml and res.returncode != 0:
        ml_path.unlink(missing_ok=True)
        ml_text = ""
    outcome = classify(res.returncode, output, has_gadti)
    return outcome, res.returncode, output, gadti, ml_text


def run_ocaml_check(ml_text, assertion):
    subprocess.run(
        ["ocaml", "-noinit", "-stdin"],
        input=ml_text + "\n" + assertion + "\n",
        text=True,
        check=True,
        capture_output=True,
        timeout=15,
    )


def scale_fn_source(coeff, caller_line, int_type, *, impl="fun _ -> 0"):
    return (
        f'external let scale : ∀i. {int_type} i → {int_type} ({coeff} i + {coeff} i) = "{impl}"\n'
        + caller_line
        + "\n"
    )


def scaled_ctor_source(coeff, caller_line, px):
    return (
        "datatype Input : num\n"
        "datacons One : Input 1\n"
        "datacons Origin : Input 0\n"
        "datatype Output : num\n"
        f"datacons Scaled : ∀{px}. Input {px} ⟶ Output ({coeff} {px} + {coeff} {px})\n"
        + caller_line
        + "\n"
    )


def node_source(field, callers_text, names, *, annotated_scheme=None):
    px, py, pz = names
    a, b, c, d, rate = field
    rec_line = (
        f"let rec node : {annotated_scheme} = Step node"
        if annotated_scheme is not None
        else "let rec node = Step node"
    )
    return "\n".join([
        "datatype Node : num * num * num",
        f"datacons Step : ∀{px},{py},{pz}[1 {px} + -1 {pz} + -1≤0]. "
        f"Node ({a} {px} + {b} {py},{c} {px} + {d} {py},{rate} {pz}) ⟶ Node ({px},{py},{pz})",
        rec_line,
        "let alias = node",
        callers_text.strip(),
    ]) + "\n"


def replay_compiler(exe, *, full_stress=False, include_inference_timeout=False):
    names, _, int_type = replay_support.index_names(exe)
    px, py, pz = names
    rows = []

    def record(group, case, analysis, infer_out, check_out, note=""):
        rows.append((group, case, analysis, infer_out, check_out, note))

    def check_pair(group, case, source, analysis, exp_infer, exp_check, *,
                   base_flags=(), check_flags=DEFAULT_CHECK_FLAGS, ml_assert=None, note=""):
        with TemporaryDirectory() as folder:
            inf_out, _, inf_msg, inf_gadti, _ = run_compiler(
                exe, folder, source, ["-no_check", *base_flags]
            )
            assert inf_out == exp_infer, (case, "infer", inf_out, exp_infer, inf_msg[:300])
            chk_out, _, chk_msg, chk_gadti, ml_text = run_compiler(
                exe, folder, source, [*check_flags, *base_flags], ml=bool(ml_assert)
            )
            assert chk_out == exp_check, (case, "check", chk_out, exp_check, chk_msg[:300])
            if ml_assert and chk_out == "accepted":
                run_ocaml_check(ml_text, ml_assert)
            record(group, case, analysis, inf_out, chk_out, note)
            return inf_gadti, chk_gadti

    # ------------------------------------------------------------------
    # 0. Discriminating controls separating search exhaustion & dead code from refutation
    # ------------------------------------------------------------------
    cand_src = (
        "datatype T : int\n"
        f"datacons C : ∀n[0 ≤ n]. {int_type} n ⟶ T n\n"
        "let f = function C n -> n\n"
        "let r = f (C 1)\n"
    )
    check_pair(
        "Classifier", "compatible GADT with -num_abduction_candidates 0",
        cand_src, "valid (budget-starved)", "budget_exhausted", "budget_exhausted",
        base_flags=("-num_abduction_candidates", "0"),
        note="search exhaustion != refutation",
    )
    dead_src = (
        "datatype T : int\n"
        f"datacons A : ∀n[0 ≤ n]. {int_type} n ⟶ T n\n"
        f"let f : ∀n[0 ≤ n]. T n → {int_type} n = function\n"
        "  | A n when n <= -1 -> n\n"
        "  | A n -> n\n"
    )
    check_pair(
        "Classifier", "unreachable arm without -allow_dead_code",
        dead_src, "dead branch hint", "dead_code", "dead_code",
        note="dead-code rejection != refutation",
    )

    # ------------------------------------------------------------------
    # 1. Review 61 arithmetic overflow: in-range M', boundary M_cross, stress M
    # ------------------------------------------------------------------
    check_pair(
        "R61-overflow", "fn M' plain (scale 1, faithful impl)",
        scale_fn_source(
            IN_RANGE_HALF,
            "let plain = scale 1",
            int_type,
            impl=f"fun x -> {IN_RANGE_HALF} * x + {IN_RANGE_HALF} * x",
        ),
        "valid (2M' = M-1)", "accepted", "accepted",
        ml_assert=f"let () = assert (plain = {2 * IN_RANGE_HALF})",
        note="in-range rescaling with faithful OCaml impl",
    )
    check_pair(
        "R61-overflow", "fn M' compatible (2M')",
        scale_fn_source(IN_RANGE_HALF, f"let ok : {int_type} {2 * IN_RANGE_HALF} = scale 1", int_type),
        "valid (2M' = M-1)", "accepted", "accepted",
        note="in-range compatible control",
    )
    check_pair(
        "R61-overflow", "fn M' wrong (-2)",
        scale_fn_source(IN_RANGE_HALF, f"let wrong : {int_type} (-2) = scale 1", int_type),
        "invalid (2M' != -2)", "refuted", "refuted",
        note="in-range genuine refutation",
    )
    check_pair(
        "R61-overflow", "ctor M' plain (Scaled One)",
        scaled_ctor_source(IN_RANGE_HALF, "let plain = Scaled One", px),
        "valid (2M' = M-1)", "accepted", "accepted",
        ml_assert="let () = match plain with Scaled One -> () | _ -> assert false",
        note="in-range rescaling",
    )
    check_pair(
        "R61-overflow", "ctor M' compatible (2M')",
        scaled_ctor_source(IN_RANGE_HALF, f"let ok : Output {2 * IN_RANGE_HALF} = Scaled One", px),
        "valid (2M' = M-1)", "accepted", "accepted",
        note="in-range compatible control",
    )
    check_pair(
        "R61-overflow", "ctor M' wrong (-2)",
        scaled_ctor_source(IN_RANGE_HALF, "let wrong : Output (-2) = Scaled One", px),
        "invalid (2M' != -2)", "refuted", "refuted",
        note="in-range genuine refutation",
    )
    # Exact cliff at CROSS_HALF = 2^61 (2*CROSS_HALF = 2^62 = -MIN_INT = MAX_INT + 1).
    check_pair(
        "R61-overflow", "fn M_cross plain (scale 1)",
        scale_fn_source(CROSS_HALF, "let plain = scale 1", int_type),
        "valid (2^62 > max_int)", "value_restriction", "value_restriction",
        note="boundary cliff: +2^62 unexportable constant",
    )
    check_pair(
        "R61-overflow", "fn M_cross ok_sum (M_c+M_c)",
        scale_fn_source(CROSS_HALF, f"let ok : {int_type} ({CROSS_HALF} + {CROSS_HALF}) = scale 1", int_type),
        "valid (unevaluated sum)", "accepted", "accepted",
        note="boundary sum stays accepted",
    )
    check_pair(
        "R61-overflow", "fn M_cross wrong (-2)",
        scale_fn_source(CROSS_HALF, f"let wrong : {int_type} (-2) = scale 1", int_type),
        "invalid (2^62 != -2)", "refuted", "refuted",
        note="boundary fn still refutes cleanly",
    )
    check_pair(
        "R61-overflow", "ctor M_cross plain (Scaled One)",
        scaled_ctor_source(CROSS_HALF, "let plain = Scaled One", px),
        "valid (-2^62 = min_int)", "accepted", "accepted",
        note="boundary cliff: -2^62 fits in min_int",
    )
    check_pair(
        "R61-overflow", "ctor M_cross ok_sum (M_c+M_c)",
        scaled_ctor_source(CROSS_HALF, f"let ok : Output ({CROSS_HALF} + {CROSS_HALF}) = Scaled One", px),
        "valid (unevaluated sum)", "accepted", "accepted",
        note="boundary sum stays accepted",
    )
    check_pair(
        "R61-overflow", "ctor M_cross wrong (-2)",
        scaled_ctor_source(CROSS_HALF, "let wrong : Output (-2) = Scaled One", px),
        "invalid (2^62 != -2)", "out_of_range", "out_of_range",
        note="boundary cliff: -2^62 - 2 < min_int",
    )
    # Original stress cases at MAX_INT = 2^62 - 1.
    check_pair(
        "R61-overflow", "fn M stress plain (scale 1)",
        scale_fn_source(MAX_INT, "let plain = scale 1", int_type),
        "valid (2M > max_int)", "out_of_range", "out_of_range",
        note="original stress: unannotated hits range",
    )
    check_pair(
        "R61-overflow", "fn M stress ok_sum (M+M)",
        scale_fn_source(MAX_INT, f"let ok : {int_type} ({MAX_INT} + {MAX_INT}) = scale 1", int_type),
        "valid (unevaluated sum)", "accepted", "accepted",
        note="original stress: compatible control at i=1",
    )
    check_pair(
        "R61-overflow", "fn M stress wrong (-2)",
        scale_fn_source(MAX_INT, f"let wrong : {int_type} (-2) = scale 1", int_type),
        "invalid (2M != -2)", "refuted", "refuted",
        note="original stress: refuted today",
    )
    check_pair(
        "R61-overflow", "fn M stress origin (scale 0)",
        scale_fn_source(MAX_INT, f"let at_origin : {int_type} 0 = scale 0", int_type),
        "valid (0)", "accepted", "accepted",
        note="original stress control at i=0",
    )
    check_pair(
        "R61-overflow", "ctor M stress plain (Scaled One)",
        scaled_ctor_source(MAX_INT, "let plain = Scaled One", px),
        "valid (2M > max_int)", "out_of_range", "out_of_range",
        note="original stress: blind range failure",
    )
    check_pair(
        "R61-overflow", "ctor M stress ok_sum (M+M)",
        scaled_ctor_source(MAX_INT, f"let ok : Output ({MAX_INT} + {MAX_INT}) = Scaled One", px),
        "valid (unevaluated sum)", "out_of_range", "out_of_range",
        note="original stress: blind range failure",
    )
    check_pair(
        "R61-overflow", "ctor M stress wrong (-2)",
        scaled_ctor_source(MAX_INT, "let wrong : Output (-2) = Scaled One", px),
        "invalid (2M != -2)", "out_of_range", "out_of_range",
        note="original stress: blind range failure",
    )
    check_pair(
        "R61-overflow", "ctor M stress origin (Scaled Origin)",
        scaled_ctor_source(MAX_INT, "let at_origin : Output 0 = Scaled Origin", px),
        "valid (0)", "accepted", "accepted",
        note="original stress control at x=0",
    )

    # ------------------------------------------------------------------
    # 2. Review 62 third-guard failure: in-range O3 (r=5/4) vs original stress O9 (r=65/64)
    # ------------------------------------------------------------------
    _, o3_gadti = check_pair(
        "R62-3rd-guard", "O3 r=5/4 safe (-21/8,0,1) + ray",
        node_source(
            O3_FIELD,
            f"let root : Node (-21/8,0,1) = alias\nlet ray : ∀{px}[0≤{px}]. Node (-13/8 {px},0,{px}+1) = alias",
            names,
        ),
        "typable (N=3)", "accepted", "accepted",
        ml_assert="let () = match root with Step a -> assert (a == node && ray == node)",
        note="in-range rescaled safe + ray",
    )
    o3_scheme = R61["signature"](o3_gadti, "node")
    verify_o3_export_with_z3(o3_scheme)
    check_pair(
        "R62-3rd-guard", "O3 r=5/4 near-miss (-63/32,-9/8,1)",
        node_source(O3_FIELD, "let near : Node (-63/32,-9/8,1) = alias", names),
        "typable (N=2, wrong's ray)", "accepted", "accepted",
        note="in-range safe on wrong's direction",
    )
    check_pair(
        "R62-3rd-guard", "O3 r=5/4 unannot wrong (-49/24,-7/6,1)",
        node_source(O3_FIELD, "let wrong : Node (-49/24,-7/6,1) = alias", names),
        "guard failure at depth 2", "refuted", "refuted",
        note="in-range unannotated refutation",
    )
    check_pair(
        "R62-3rd-guard", "O3 r=5/4 annot safe (-21/8,0,1) + ray",
        node_source(
            O3_FIELD,
            f"let root : Node (-21/8,0,1) = alias\nlet ray : ∀{px}[0≤{px}]. Node (-13/8 {px},0,{px}+1) = alias",
            names,
            annotated_scheme=o3_scheme,
        ),
        "typable (N=3)", "accepted", "accepted",
        note="in-range annotated compatible control",
    )
    check_pair(
        "R62-3rd-guard", "O3 r=5/4 annot wrong (-49/24,-7/6,1)",
        node_source(O3_FIELD, "let wrong : Node (-49/24,-7/6,1) = alias", names, annotated_scheme=o3_scheme),
        "guard failure at depth 2", "refuted", "refuted",
        note="in-range annotated refutation",
    )
    # Original O9 stress cases preserved separately.
    _, o9_gadti = check_pair(
        "R62-3rd-guard", "O9 r=65/64 unannot safe (-51/25,0,1)",
        node_source(O9_FIELD, "let root : Node (-51/25,0,1) = alias", names),
        "typable (N=3)", "accepted", "accepted",
        note="original stress safe caller",
    )
    o9_scheme = R61["signature"](o9_gadti, "node")
    check_pair(
        "R62-3rd-guard", "O9 r=65/64 safe + -no_cycles",
        node_source(O9_FIELD, "let root : Node (-51/25,0,1) = alias", names),
        "typable (N=3)", "out_of_range", "out_of_range",
        base_flags=("-no_cycles",),
        note="smoking-gun: safe caller overflows fallback",
    )
    check_pair(
        "R62-3rd-guard", "O9 r=65/64 unannot wrong (289/675,-952/675,1)",
        node_source(O9_FIELD, "let wrong : Node (289/675,-952/675,1) = alias", names),
        "guard failure at depth 2", "out_of_range", "out_of_range",
        note="original stress: fallback overflows at pass 8",
    )
    check_pair(
        "R62-3rd-guard", "O9 r=65/64 annot safe (-51/25,0,1)",
        node_source(O9_FIELD, "let root : Node (-51/25,0,1) = alias", names, annotated_scheme=o9_scheme),
        "typable (N=3)", "accepted", "accepted",
        note="original stress annotated compatible control",
    )
    check_pair(
        "R62-3rd-guard", "O9 r=65/64 annot wrong (289/675,-952/675,1)",
        node_source(O9_FIELD, "let wrong : Node (289/675,-952/675,1) = alias", names, annotated_scheme=o9_scheme),
        "guard failure at depth 2", "refuted", "refuted",
        note="original stress annotated refutation",
    )
    # Review 62's other negative controls (unit square and order-6 hexagon) already refute in range.
    sq_src = R62["square_source"](replay_support.sorted_indices(exe))
    check_pair(
        "R62-other", "Square box [0,1]^2",
        sq_src, "typable (simplex lift)", "accepted", "accepted",
        note="existing R62 in-range control",
    )
    check_pair(
        "R62-other", "Square outside (2,0)",
        sq_src + "let outside : Square (2,0) = square\n",
        "outside [0,1]^2", "refuted", "refuted",
        note="existing R62 genuine refutation",
    )
    hex_fields = [
        (F(1, 2), F(-3, 2), F(1, 2), F(1, 2), F(6, 5)),
        (F(1, 2), F(3, 2), F(-1, 2), F(1, 2), F(9)),
    ]
    hex_base = R61["weighted_source"](False, hex_fields, names=names).split("let root")[0]
    hex_ok = hex_base + "let edge : Node (1,0,0) = alias\n"
    check_pair(
        "R62-other", "Hexagon finite-group edge (1,0,0)",
        hex_ok, "typable (order 6)", "accepted", "accepted",
        note="existing R62 exact domain",
    )
    check_pair(
        "R62-other", "Hexagon finite-group wrong (2,2,1)",
        hex_ok + "let wrong : Node (2,2,1) = alias\n",
        "guard failure at depth 5", "refuted", "refuted",
        note="existing R62 genuine refutation",
    )

    # ------------------------------------------------------------------
    # 3. Review 61 fold family: accepted, refuted, undecided, rlimit-cleared, timed-out
    # ------------------------------------------------------------------
    # Small Euclidean unannotated pair: (3/5, -4/5; 4/5, 3/5), r = 2 (denominator 5).
    euc_base = (
        "datatype Probe : num * num * num\n"
        f"datacons Spin : ∀{px},{py},{pz}[{px}≤1+{pz}]. "
        f"Probe (3/5 {px} + -4/5 {py},4/5 {px} + 3/5 {py},2 {pz}) ⟶ Probe ({px},{py},{pz})\n"
        "let rec probe = Spin probe\n"
    )
    check_pair(
        "R61-folds", "Euclidean (3/5,r=2) unannot safe (2,0,1)",
        euc_base + "let use : Probe (2,0,1) = probe\n",
        "typable", "accepted", "accepted",
        note="in-range unannotated safe control",
    )
    check_pair(
        "R61-folds", "Euclidean (3/5,r=2) unannot bad (3,0,1)",
        euc_base + "let use : Probe (3,0,1) = probe\n",
        "guard failure at depth 0", "refuted", "refuted",
        note="in-range unannotated refutation",
    )

    # Slowly rotating family n=2 (decides cleanly at default rlimit).
    cs2, rate2, depth2 = R59["family"](2)
    w2 = R59["folded_source"](cs2, rate2, 1, depth2, True, names=names)
    u2 = re.sub(r"let rec probe : [^\n]+", "let rec probe = Spin probe", w2)
    w2_inf_g, w2_chk_g = check_pair("R61-folds", "family n=2 written (depth 5)", w2, "valid (FoldedCycle)", "accepted", "accepted")
    verify_exported_folded_scheme(R61["signature"](w2_inf_g, "probe"), cs2, rate2, variant="written")
    verify_exported_folded_scheme(R61["signature"](w2_chk_g, "probe"), cs2, rate2, variant="written")
    inf2_gadti, chk2_gadti = check_pair("R61-folds", "family n=2 unannot (depth 6)", u2, "valid (FoldedCycle)", "accepted", "accepted")
    sch2 = R61["signature"](inf2_gadti, "probe")
    verify_exported_folded_scheme(sch2, cs2, rate2, variant="inferred")
    verify_exported_folded_scheme(R61["signature"](chk2_gadti, "probe"), cs2, rate2, variant="inferred")
    re2_inf_g, re2_chk_g = check_pair(
        "R61-folds", "family n=2 re-entry (depth 6)",
        u2.replace("let rec probe = Spin probe", f"let rec probe : {sch2} = Spin probe"),
        "valid (FoldedCycle)", "accepted", "accepted",
    )
    verify_exported_folded_scheme(R61["signature"](re2_inf_g, "probe"), cs2, rate2, variant="inferred")
    verify_exported_folded_scheme(R61["signature"](re2_chk_g, "probe"), cs2, rate2, variant="inferred")
    check_pair(
        "R61-folds", "family n=2 written bad caller (3,0,1)",
        w2.replace("Probe (2,0,1)", "Probe (3,0,1)"),
        "outside disk", "refuted", "refuted",
        note="in-range written refutation",
    )
    check_pair(
        "R61-folds", "family n=2 written bad field (10,0,1)",
        w2.replace(f"15/17 {px} + -8/17 {py},8/17 {px} + 15/17 {py},1025/1024 {pz}", "10,0,1"),
        "non-closing field", "refuted", "refuted",
        note="in-range written refutation",
    )
    check_pair(
        "R61-folds", "family n=2 unannot bad caller (3,0,1)",
        u2.replace("Probe (2,0,1)", "Probe (3,0,1)"),
        "guard failure at depth 0", "out_of_range", "out_of_range",
        note="fallback overflows (17*1024)^k",
    )

    # Threshold case n=3: written accepted at 1M; unannotated & re-entry undecided at 1M, accepted at 5M.
    cs3, rate3, depth3 = R59["family"](3)
    w3 = R59["folded_source"](cs3, rate3, 1, depth3, True, names=names)
    u3 = re.sub(r"let rec probe : [^\n]+", "let rec probe = Spin probe", w3)
    w3_inf_g, w3_chk_g = check_pair("R61-folds", "family n=3 written (depth 7, 1 cap)", w3, "valid (FoldedCycle)", "accepted", "accepted")
    verify_exported_folded_scheme(R61["signature"](w3_inf_g, "probe"), cs3, rate3, variant="written")
    verify_exported_folded_scheme(R61["signature"](w3_chk_g, "probe"), cs3, rate3, variant="written")
    inf3_gadti, _ = check_pair(
        "R61-folds", "family n=3 unannot (depth 7, 2 caps, 1M)",
        u3, "valid (FoldedCycle)", "accepted", "undecided",
        note="rlimit 10M cutoff",
    )
    sch3 = R61["signature"](inf3_gadti, "probe")
    verify_exported_folded_scheme(sch3, cs3, rate3, variant="inferred")
    _, chk3_hi_g = check_pair(
        "R61-folds", "family n=3 unannot (-check_rlimit 5M)",
        u3, "valid (FoldedCycle)", "accepted", "accepted",
        check_flags=("-check_timeout", "60000", "-check_rlimit", "5000000"),
        note="isolates obstacle: 5M rlimit decides unsat",
    )
    verify_exported_folded_scheme(R61["signature"](chk3_hi_g, "probe"), cs3, rate3, variant="inferred")
    re3 = u3.replace("let rec probe = Spin probe", f"let rec probe : {sch3} = Spin probe")
    re3_inf_g, _ = check_pair(
        "R61-folds", "family n=3 re-entry (1M)",
        re3, "valid (FoldedCycle)", "accepted", "undecided",
        note="same rlimit cutoff on re-entry",
    )
    verify_exported_folded_scheme(R61["signature"](re3_inf_g, "probe"), cs3, rate3, variant="inferred")
    _, re3_chk_hi_g = check_pair(
        "R61-folds", "family n=3 re-entry (-check_rlimit 5M)",
        re3, "valid (FoldedCycle)", "accepted", "accepted",
        check_flags=("-check_timeout", "60000", "-check_rlimit", "5000000"),
        note="5M rlimit accepts re-entry",
    )
    verify_exported_folded_scheme(R61["signature"](re3_chk_hi_g, "probe"), cs3, rate3, variant="inferred")

    # Larger stress cases n=4, 8, 12, 18: verify EVERY exported scheme (written,
    # unannotated, and re-entry) row-by-row against FoldedCycle hypotheses.
    for n in (4, 8, 12, 18):
        cs, rate, depth = R59["family"](n)
        w = R59["folded_source"](cs, rate, 1, depth, True, names=names)
        u = re.sub(r"let rec probe : [^\n]+", "let rec probe = Spin probe", w)
        if full_stress:
            w_inf_g, _ = check_pair(
                "R61-folds", f"family n={n} written (depth {depth})",
                w, "valid (FoldedCycle)", "accepted", "undecided",
                note="original stress: undecided at 60s/1M",
            )
            inf_g, _ = check_pair(
                "R61-folds", f"family n={n} unannot",
                u, "valid (FoldedCycle)", "accepted", "undecided",
                note="original stress: undecided at 60s/1M",
            )
        else:
            with TemporaryDirectory() as folder:
                w_out, _, w_msg, w_inf_g, _ = run_compiler(exe, folder, w, ["-no_check"])
                assert w_out == "accepted", (n, "written -no_check", w_out, w_msg[:200])
                u_out, _, u_msg, inf_g, _ = run_compiler(exe, folder, u, ["-no_check"])
                assert u_out == "accepted", (n, "unannot -no_check", u_out, u_msg[:200])
                record("R61-folds", f"family n={n} written/unannot (-no_check)", "valid (FoldedCycle)", "accepted", "skipped (--full-stress)", f"depth {depth}")
        w_depth, _, _ = verify_exported_folded_scheme(R61["signature"](w_inf_g, "probe"), cs, rate, variant="written")
        assert w_depth == depth
        sch = R61["signature"](inf_g, "probe")
        inf_depth, _, _ = verify_exported_folded_scheme(sch, cs, rate, variant="inferred")
        re_src = u.replace("let rec probe = Spin probe", f"let rec probe : {sch} = Spin probe")
        with TemporaryDirectory() as folder:
            re_out, _, re_msg, re_inf_g, _ = run_compiler(exe, folder, re_src, ["-no_check"])
            assert re_out == "accepted", (n, "re-entry -no_check", re_out, re_msg[:200])
        re_depth, _, _ = verify_exported_folded_scheme(R61["signature"](re_inf_g, "probe"), cs, rate, variant="inferred")
        assert re_depth == inf_depth
        re_chk_label = "not run (n=3 pins re-entry)" if full_stress else "skipped (--full-stress)"
        record("R61-folds", f"family n={n} re-entry (-no_check)", f"valid (depth {inf_depth})", "accepted", re_chk_label, "written+unannot+re-entry verified")

    # Explicit solver-timeout control: n=12 written with -check_timeout 2000 -check_rlimit 0.
    cs12, rate12, depth12 = R59["family"](12)
    w12 = R59["folded_source"](cs12, rate12, 1, depth12, True, names=names)
    check_pair(
        "R61-folds", "family n=12 written (-check_timeout 2000 -check_rlimit 0)",
        w12, "valid (FoldedCycle)", "accepted", "timed_out",
        check_flags=("-check_timeout", "2000", "-check_rlimit", "0"),
        note="pure solver timeout control",
    )

    # Review 61 partial rigid vs flexible caller control (lines 350-351 of review 61).
    small_src = R59["folded_source"](R59["rotation"](F(1, 2)), 2, F(1, 7), 1, names=names)
    partial_rigid = small_src.replace(f"Probe (1,0,{pz}) = probe", f"Probe (10,0,{pz}) = probe")
    partial_flex = partial_rigid.replace(f"[1/7≤{pz}]", f"[1/7≤{pz} ∧ _]")
    check_pair(
        "R61-folds", "partial caller rigid (10,0,z)",
        partial_rigid, "needs 9 <= z (rigid contract)", "refuted", "refuted",
        note="rigid contract refuses strengthening",
    )
    _, flex_gadti = check_pair(
        "R61-folds", "partial caller flexible (10,0,z with _)",
        partial_flex, "valid with 9 <= z", "accepted", "accepted",
        note="flexible contract infers 9 <= z",
    )
    assert re.search(r"∀(\w+)\[9 ≤ \1 ∧ \(1/7\) ≤ \1\]\. Probe \(10, 0, \1\)", R61["signature"](flex_gadti, "use"))

    # Optional wall-clock inference-timeout stress case: n=2 written depth 4 (proven
    # infeasible at caller (2, 0, 1) by verify_n2_depth4_infeasible()), where rigid
    # fallback search over 10 private vars outlives a 15 s cap.
    if include_inference_timeout:
        w2_shallow = R59["folded_source"](cs2, rate2, 1, 4, True, names=names)
        with TemporaryDirectory() as folder:
            t_inf, _, _, _, _ = run_compiler(
                exe, folder, w2_shallow, ["-no_check"], timeout=15, allow_subprocess_timeout=True
            )
            assert t_inf == "subprocess_timed_out", t_inf
            t_chk, _, _, _, _ = run_compiler(
                exe, folder, w2_shallow, list(DEFAULT_CHECK_FLAGS), timeout=15, allow_subprocess_timeout=True
            )
            assert t_chk == "subprocess_timed_out", t_chk
            record("R61-folds", "family n=2 written depth 4 (15s cap)", "infeasible (Farkas witness)", t_inf, t_chk, "inference wall-clock timeout")

    # Summary table.
    print(f"\n{'Group':14} {'Case':56} {'Analysis':27} {'-no_check':18} {'Checked':22} Note")
    print("-" * 165)
    for group, case, analysis, inf_o, chk_o, note in rows:
        print(f"{group:14} {case:56} {analysis:27} {inf_o:18} {chk_o:22} {note}")
    seen_classes = {r[3] for r in rows} | {r[4] for r in rows}
    required = {
        "accepted", "refuted", "undecided", "out_of_range",
        "timed_out", "budget_exhausted", "dead_code",
    }
    assert required.issubset(seen_classes), (required - seen_classes, seen_classes)
    print(f"\nVerified {len(rows)} cases covering all required outcome classes: {sorted(required)}.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, help="InvarGenT executable")
    parser.add_argument(
        "--full-stress",
        action="store_true",
        help="also run 60s independent checking on n=4, 8, 12, 18 stress cases",
    )
    parser.add_argument(
        "--include-inference-timeout",
        action="store_true",
        help="also run the 15s wall-clock inference-timeout control (n=2 written depth 4)",
    )
    args = parser.parse_args()
    verify_overflow_arithmetic()
    verify_o3_geometry()
    verify_folded_family_algebra()
    print("Standalone exact arithmetic, O3/O9 geometry, and FoldedCycle algebra checks passed.", flush=True)
    if args.compiler:
        replay_compiler(
            args.compiler.resolve(),
            full_stress=args.full_stress,
            include_inference_timeout=args.include_inference_timeout,
        )


if __name__ == "__main__":
    main()

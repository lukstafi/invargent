"""Independent Z3 checks for review 40's guard cut under disjunction (#694)."""
from pathlib import Path
import re
import runpy

import z3

HERE = Path(__file__).resolve().parent


def check_verdict(solver, expected, label):
    verdict = solver.check()
    if verdict == z3.unknown:
        raise AssertionError(f"{label}: solver returned unknown ({solver.reason_unknown()})")
    if verdict != expected:
        raise AssertionError(f"{label}: expected {expected}, got {verdict}")
    return solver.model() if verdict == z3.sat else None


def check_sat(formulas, label):
    s = z3.Solver()
    s.add(*formulas)
    return check_verdict(s, z3.sat, label)


def check_unsat(formulas, label):
    s = z3.Solver()
    s.add(*formulas)
    check_verdict(s, z3.unsat, label)


def check_entails(premise, conclusion, label):
    """Require a live premise and verify premise ⊨ conclusion."""
    check_sat(premise, f"{label} (premise live)")
    check_unsat([*premise, z3.Not(conclusion)], f"{label} (entailment)")


def check_not_entails(premise, conclusion, label):
    """Require a live premise and a countermodel to conclusion."""
    check_sat(premise, f"{label} (premise live)")
    return check_sat([*premise, z3.Not(conclusion)], f"{label} (countermodel)")


def check_control_family(sort_name, mk_var):
    i, k = mk_var("i"), mk_var("k")
    box = [0 <= i, i <= 1, 0 <= k, k <= 4]
    binding = (k == 0)

    # 1. Conjunction: opposing bounds force k = 0.
    check_entails([*box, k <= 0], binding, f"{sort_name}: conjunction")

    # 2. Both arms live (disjoint witnesses (0, 0) and (1, 0)): H holds globally.
    arm_left = (k + i <= 0)
    arm_right = (k + 1 - i <= 0)
    check_sat([*box, arm_left, i == 0, k == 0], f"{sort_name}: shared left witness")
    check_sat([*box, arm_right, i == 1, k == 0], f"{sort_name}: shared right witness")
    check_entails([*box, arm_left], binding, f"{sort_name}: shared left arm")
    check_entails([*box, arm_right], binding, f"{sort_name}: shared right arm")
    for order, disj in (("LR", z3.Or(arm_left, arm_right)),
                        ("RL", z3.Or(arm_right, arm_left))):
        check_entails([*box, disj], binding, f"{sort_name}: shared both live ({order})")

    # Identical live arms (resolved directly by propagate).
    check_entails([*box, z3.Or(k <= 0, k <= 0)], binding, f"{sort_name}: equal live arms")

    # 3. One arm only: k <= 0 forces k = 0, while 1 <= i permits (1, 1).
    one_l, one_r = (k <= 0), (1 <= i)
    check_entails([*box, one_l], binding, f"{sort_name}: one-arm left forces H")
    check_sat([*box, one_r, i == 1, k == 1], f"{sort_name}: one-arm right witness (1,1)")
    check_not_entails([*box, one_r], binding, f"{sort_name}: one-arm right fails H")
    for order, disj in (("LR", z3.Or(one_l, one_r)), ("RL", z3.Or(one_r, one_l))):
        check_not_entails([*box, disj], binding, f"{sort_name}: one-arm global fails ({order})")

    # Runnable negative control: D = (k <= 1), C = (2*k <= 1).
    prem = z3.And(*box, z3.Or(one_l, one_r))
    guard = (k <= 1)
    concl = (2 * k <= 1)
    orig_sys = z3.And(prem, z3.Implies(guard, concl))
    cut_sys = z3.And(prem, z3.Implies(z3.And(guard, binding), concl))
    # Strengthened implication holds on every model of prem.
    check_unsat([prem, z3.And(guard, binding), z3.Not(concl)],
                f"{sort_name}: negative control cut row holds")
    # (1, 0) keeps the strengthened guard live.
    check_sat([prem, guard, binding, i == 1, k == 0],
              f"{sort_name}: negative control live cut witness (1,0)")
    # (1, 1) satisfies the cut system and violates the original system.
    check_sat([cut_sys, z3.Not(orig_sys), i == 1, k == 1],
              f"{sort_name}: negative control refutes global cut at (1,1)")
    # Branch-local cut preserves equivalence pointwise.
    local_sys = z3.Or(
        z3.And(*box, one_l, z3.Implies(z3.And(guard, binding), concl)),
        z3.And(*box, one_r, z3.Implies(guard, concl)),
    )
    check_unsat([orig_sys != local_sys], f"{sort_name}: branch-local cut equivalence")

    # 4. Inconsistent branch:
    # (a) Constant-refuted (i = 0 refutes 1 <= i).
    check_sat([*box, i == 0, one_l, k == 0], f"{sort_name}: const-inconsistent live arm")
    check_unsat([*box, i == 0, one_r], f"{sort_name}: const-inconsistent dead arm")
    for order, disj in (("LR", z3.Or(one_l, one_r)), ("RL", z3.Or(one_r, one_l))):
        check_entails([*box, i == 0, disj], binding,
                      f"{sort_name}: const-inconsistent branch ({order})")

    # (b) Inequality-only refuted without pinning i (2*i <= 1 under B, and i <= 0 without 0 <= i).
    check_unsat([*box, 2 * i <= 1, one_r], f"{sort_name}: half-bound dead arm")
    check_unsat([i <= 0, 0 <= k, k <= 4, one_r], f"{sort_name}: nonpos-flag dead arm")
    for order, disj in (("LR", z3.Or(one_l, one_r)), ("RL", z3.Or(one_r, one_l))):
        check_entails([*box, 2 * i <= 1, disj], binding,
                      f"{sort_name}: half-bound inconsistent branch ({order})")
        check_entails([i <= 0, 0 <= k, k <= 4, disj], binding,
                      f"{sort_name}: nonpos-flag inconsistent branch ({order})")

    # 5. Entire premise inconsistent: no live valuation.
    check_unsat([*box, i == 0, z3.Or(one_l, one_r), 1 <= k],
                f"{sort_name}: entire premise inconsistent")


def parse_two_client_source():
    """Reuse jca/agent-collab/interior_result_key.gadt and swap_flags from review 40."""
    rev40 = runpy.run_path(str(HERE / "thesis-review-40.py"))
    source = rev40["SOURCE"]
    definition, clients = source.split("test ", 1)
    reversed_clients = rev40["swap_flags"](clients)

    pre_match = re.search(r"let rec run : ∀([^[]+)\[([^\]]+)\]\.", definition)
    post_match = re.search(r"∃(\w+)\[([^\]]+)\]\.", definition)
    assert pre_match and post_match, "could not locate run's scheme in interior_result_key.gadt"
    assert "run 0 4" in clients and "run 1 4" in clients
    assert clients.index("run 0 4") < clients.index("run 1 4")
    assert reversed_clients.index("run 1 4") < reversed_clients.index("run 0 4")
    return pre_match.group(2), post_match.group(2)


def parse_linear_expr(text, mk_var):
    """Parse an additive linear expression like `x+l + -n` or `1 + -i`."""
    total = 0
    for piece in text.split("+"):
        tok = piece.strip()
        if not tok:
            continue
        sign = -1 if tok.startswith("-") else 1
        body = tok[1:].strip() if tok.startswith("-") else tok
        if re.fullmatch(r"\d+", body):
            total = total + sign * int(body)
        elif re.fullmatch(r"[A-Za-z_]\w*", body):
            total = total + sign * mk_var(body)
        else:
            raise AssertionError(f"unexpected linear token: {tok!r} in {text!r}")
    return total


def parse_gadt_atoms(atoms_text, mk_var):
    """Parse the written conjunction of `≤`, `=`, and `min(..., ...)≤0` atoms."""
    atoms = []
    for raw in atoms_text.split("∧"):
        atom = raw.strip()
        m_min = re.fullmatch(r"min\s*\(([^,]+),([^)]+)\)\s*≤\s*0", atom)
        if m_min:
            a = parse_linear_expr(m_min.group(1), mk_var)
            b = parse_linear_expr(m_min.group(2), mk_var)
            atoms.append(z3.Or(a <= 0, b <= 0))
            continue
        m_cmp = re.fullmatch(r"(.+?)\s*(≤|=)\s*(.+)", atom)
        if not m_cmp:
            raise AssertionError(f"unexpected written atom: {atom!r}")
        lhs = parse_linear_expr(m_cmp.group(1), mk_var)
        rhs = parse_linear_expr(m_cmp.group(3), mk_var)
        atoms.append(lhs <= rhs if m_cmp.group(2) == "≤" else lhs == rhs)
    return z3.And(*atoms)


def check_two_clients(sort_name, mk_var):
    pre_text, post_text = parse_two_client_source()

    i, n, x, l = map(mk_var, ("i", "n", "x", "l"))
    written_adm = z3.And(0 <= i, i <= 1, 2 <= n, 0 <= x, x <= n, z3.Or(x <= 0, 1 - i <= 0))
    written_open = z3.And(0 <= l, l <= i, z3.Or(x + l - n <= 0, n - x <= 0))
    check_unsat([parse_gadt_atoms(pre_text, mk_var) != written_adm],
                f"{sort_name}: written precondition matches interior_result_key.gadt")
    check_unsat([parse_gadt_atoms(post_text, mk_var) != written_open],
                f"{sort_name}: written postcondition matches interior_result_key.gadt")

    def adm(f, w, k):
        return z3.And(0 <= f, f <= 1, 2 <= w, 0 <= k, k <= w, z3.Or(k <= 0, 1 - f <= 0))

    def opening(f, w, k, r):
        return z3.And(0 <= r, r <= f, z3.Or(k + r <= w, w <= k))

    f1, n1, k1, r1 = map(mk_var, ("f1", "n1", "k1", "r1"))
    f2, n2, k2, r2 = map(mk_var, ("f2", "n2", "k2", "r2"))

    # Order 0, 1: only the first client (flag 0) is unconditional; the second
    # client's admission A2 (flag 1) is guarded by O1, as in client_rows.
    p_01 = [f1 == 0, n1 == 4, adm(f1, n1, k1)]
    o1_01 = opening(f1, n1, k1, r1)
    a2_01 = z3.And(f2 == 1, n2 == 4, adm(f2, n2, k2))
    o2_01 = opening(f2, n2, k2, r2)
    check_entails(p_01, k1 == 0, f"{sort_name}: order 0,1 forces k1 = 0")
    check_not_entails([*p_01, o1_01, a2_01], k2 == 0,
                      f"{sort_name}: order 0,1 leaves k2 unfixed under O1 ∧ A2")
    # Outside O1 (e.g. r1 = 1), O1 → A2 holds vacuously even for k2 = 5.
    check_sat([*p_01, z3.Not(o1_01), z3.Implies(o1_01, a2_01),
               k1 == 0, r1 == 1, f2 == 1, n2 == 4, k2 == 5],
              f"{sort_name}: order 0,1 keeps A2 guarded outside O1")
    # Distinct payloads: k1 = 0, k2 = 1 both open cleanly at width 4.
    check_sat([*p_01, o1_01, a2_01, o2_01, k1 == 0, k2 == 1, r1 == 0, r2 == 1],
              f"{sort_name}: order 0,1 distinct payloads with nonzero k2")
    # Importing k1 = 0 into O1 refutes the second arm n1 <= k1.
    check_unsat([*p_01, o1_01, k1 == 0, n1 <= k1],
                f"{sort_name}: order 0,1 refutes n1 <= k1 inside O1")

    # Order 1, 0: first client (flag 1) permits full [0, 4]; second client (flag 0)
    # is guarded by O1 and forces k2 = 0 only under O1 (so O1 ∧ O2 may import k2 = 0).
    p_10 = [f1 == 1, n1 == 4, adm(f1, n1, k1)]
    o1_10 = opening(f1, n1, k1, r1)
    a2_10 = z3.And(f2 == 0, n2 == 4, adm(f2, n2, k2))
    o2_10 = opening(f2, n2, k2, r2)
    check_not_entails(p_10, k1 == 0, f"{sort_name}: order 1,0 leaves k1 unfixed")
    check_sat([*p_10, o1_10, a2_10, o2_10, k1 == 2, r1 == 1, k2 == 0, r2 == 0],
              f"{sort_name}: order 1,0 joint live witness with distinct payloads")
    # Ranked conditional entailment for target guard O1 ∧ O2:
    check_entails([*p_10, o1_10, o2_10, z3.Implies(o1_10, a2_10)], k2 == 0,
                  f"{sort_name}: order 1,0 forces k2 = 0 under O1 ∧ O2")
    # Countermodel outside O1: O1 → A2 holds vacuously while k2 = 1 ≠ 0,
    # so the guarded provider alone cannot justify an unconditional import of k2 = 0.
    check_sat([*p_10, z3.Not(o1_10), z3.Implies(o1_10, a2_10),
               k1 == 2, r1 == 3, f2 == 0, n2 == 4, k2 == 1, r2 == 0],
              f"{sort_name}: order 1,0 outside-O1 countermodel")
    check_not_entails([*p_10, z3.Implies(o1_10, a2_10)], k2 == 0,
                      f"{sort_name}: order 1,0 does not force k2 = 0 unconditionally")


def main():
    for sort_name, mk_var in (("Real", z3.Real), ("Int", z3.Int)):
        check_control_family(sort_name, mk_var)
        check_two_clients(sort_name, mk_var)
    print("Verified review 40 guard-cut controls and both client orders over Real and Int.")


if __name__ == "__main__":
    main()

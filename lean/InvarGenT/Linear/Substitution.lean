import InvarGenT.Linear.Fold

namespace InvarGenT.Linear.Presburger
open Indexed

/-- The candidate value for the variable is numerator / denominator.
    Require exact division before substituting in any predicate. -/
structure Candidate where
  denominator : Nat
  positive : denominator ≠ 0
  numerator : Row
deriving Repr

namespace Candidate

variable (c : Candidate) (x : Name)

def Exact (ρ : Val) (z : Int) := c.numerator.eval ρ = (c.denominator : Int) * z

def scaled (r : Row) :=
  (c.numerator.scale (slope x r)).add ((rest x r).scale c.denominator)

theorem eval_scaled {ρ : Val} {z : Int} (e : c.Exact ρ z) (r : Row) :
    (c.scaled x r).eval ρ = (c.denominator : Int) * r.eval (assign ρ x z) := by
  unfold Exact at e
  rw [scaled,Row.eval_add,Row.eval_scale,Row.eval_scale,e,separate,Int.mul_add,Int.mul_left_comm]

/-- Clear denominators throughout the formula. A divisibility test
    unaffected by this substitution can keep its original modulus. -/
def subst : QF → QF
  | .bool b => .bool b
  | .ge r => .check (c.scaled x r)
  | .dvd m r =>
    if slope x r = 0 then .divides (m+1) (rest x r)
    else .divides (c.denominator * (m+1)) (c.scaled x r)
  | .and p q => .both (subst p) (subst q)
  | .or p q => .either (subst p) (subst q)
  | .not p => .neg (subst p)

theorem subst_iff {ρ : Val} {z : Int} (e : c.Exact ρ z) (p : QF) :
    (c.subst x p).eval ρ ↔ p.eval (assign ρ x z) := by
  have h := c.positive
  have pos : 0 < (c.denominator : Int) := by omega
  induction p with
  | bool => rfl
  | ge r =>
    simp only [subst,QF.eval_check,c.eval_scaled x e,QF.eval,decide_eq_true_iff]
    exact ⟨fun hh => Int.le_of_mul_le_mul_left (by simpa using hh) pos,
      Int.mul_nonneg (Int.le_of_lt pos)⟩
  | dvd m r =>
    simp only [subst,QF.eval,decide_eq_true_iff]
    split
    · rename_i hc
      rw [QF.eval_divides _ (Nat.succ_ne_zero m),separate,hc,Int.zero_mul,Int.zero_add]
    · rw [QF.eval_divides _ (Nat.mul_ne_zero h (Nat.succ_ne_zero m)),Int.natCast_mul,
        c.eval_scaled x e,Int.mul_dvd_mul_iff_left (by omega)]
  | and p q ih jh => rw [subst,QF.eval_both,QF.eval,Bool.and_eq_true]; exact and_congr ih jh
  | or p q ih jh => rw [subst,QF.eval_either,QF.eval,Bool.or_eq_true]; exact or_congr ih jh
  | not p ih =>
    rw [subst,QF.eval_neg,QF.eval,Bool.not_eq_true',← Bool.not_eq_true]
    exact not_congr ih

def branch (p : QF) : QF :=
  .both (.divides c.denominator c.numerator) (c.subst x p)

theorem branch_iff (ρ : Val) (p : QF) :
    (c.branch x p).eval ρ ↔ ∃ z, c.Exact ρ z ∧ p.eval (assign ρ x z) := by
  rw [branch,QF.eval_both,QF.eval_divides ρ c.positive]
  constructor
  · rintro ⟨⟨z,e⟩,ok⟩
    exact ⟨z,e,(c.subst_iff x e p).mp ok⟩
  · rintro ⟨z,e,ok⟩
    exact ⟨⟨z,e⟩,(c.subst_iff x e p).mpr ok⟩

end Candidate
end InvarGenT.Linear.Presburger

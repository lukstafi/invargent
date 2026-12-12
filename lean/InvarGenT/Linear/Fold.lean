import InvarGenT.Linear.Period

namespace InvarGenT.Linear.Presburger.QF
open Indexed

/-- Fold constant predicates as they arise in the substitutions. -/
def check (r : Row) : QF :=
  if r.terms.isEmpty then .bool (decide (0 ≤ r.constant)) else .ge r

def divides (m : Nat) (r : Row) : QF :=
  if m = 1 then .bool true
  else if r.terms.isEmpty then .bool (decide ((m : Int) ∣ r.constant))
  else .dvd (m-1) r

def both : QF → QF → QF
  | .bool true, p | p, .bool true => p
  | .bool false, _ | _, .bool false => .bool false
  | p,q => .and p q

def either : QF → QF → QF
  | .bool false, p | p, .bool false => p
  | .bool true, _ | _, .bool true => .bool true
  | p,q => .or p q

def neg : QF → QF
  | .bool b => .bool (!b)
  | .not p => p
  | p => .not p

def any {α : Type} (f : α → QF) : List α → QF
  | [] => .bool false
  | x :: xs => either (f x) (any f xs)

variable (ρ : Val)

@[simp] theorem eval_check (r : Row) : (check r).eval ρ ↔ 0 ≤ r.eval ρ := by
  unfold check
  split
  · rename_i h
    simp [eval,Row.eval,List.isEmpty_iff.mp h,Row.dot]
  · simp [eval]

theorem eval_divides {m : Nat} (hm : m ≠ 0) (r : Row) :
    (divides m r).eval ρ ↔ (m : Int) ∣ r.eval ρ := by
  unfold divides
  split
  · subst m; simp [eval]
  split
  · rename_i h
    simp [eval,Row.eval,List.isEmpty_iff.mp h,Row.dot]
  · simp [eval,show m - 1 + 1 = m by omega]

@[simp] theorem eval_both (p q : QF) : (both p q).eval ρ ↔ p.eval ρ ∧ q.eval ρ := by
  unfold both
  split <;> simp [eval]

@[simp] theorem eval_either (p q : QF) : (either p q).eval ρ ↔ p.eval ρ ∨ q.eval ρ := by
  unfold either
  split <;> simp [eval]

@[simp] theorem eval_neg (p : QF) : p.neg.eval ρ ↔ ¬p.eval ρ := by
  unfold neg
  split <;> simp [eval]

@[simp] theorem eval_any {α : Type} (f : α → QF) (xs : List α) :
    (any f xs).eval ρ ↔ ∃ x ∈ xs, (f x).eval ρ := by
  induction xs <;> simp_all [any,eval]

end InvarGenT.Linear.Presburger.QF

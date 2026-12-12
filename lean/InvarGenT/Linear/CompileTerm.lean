import InvarGenT.Linear.Encode
import InvarGenT.Linear.Fold

namespace InvarGenT.Linear.Presburger
open Indexed

def pair (f : QF → QF → QF) (a b : Option QF) : Option QF :=
  match a,b with
  | some p,some q => some (f p q)
  | _,_ => none

theorem pair_some {f : QF → QF → QF} {a b : Option QF} {p : QF}
    (h : pair f a b = some p) : ∃ l r, a = some l ∧ b = some r ∧ p = f l r := by
  cases a <;> cases b <;> simp_all [pair]

def branch (d : Row) (p q : QF) : QF :=
  let test := QF.check d
  (test.both p).either (test.neg.both q)

theorem branch_iff (ρ : Val) (d : Row) (p q : QF) :
    (branch d p q).eval ρ ↔
      if 0 ≤ d.eval ρ then p.eval ρ = true else q.eval ρ = true := by
  by_cases h : 0 ≤ d.eval ρ <;> simp [branch,h]

/-- The continuation receives an affine row on each path. Min and
    max fork the continuation with complementary integer guards. -/
abbrev Continuation := Row → Option QF

def applyOp (op : Indexed.Op) (a b : Row) (k : Continuation) : Option QF :=
  match op with
  | .min => pair (branch (b.sub a)) (k a) (k b)
  | .max => pair (branch (b.sub a)) (k b) (k a)
  | _ => (operation op a b).bind k

def term : Indexed.Num → Continuation → Option QF
  | .var x,k => k (Row.var x)
  | .lit n,k => k (Row.lit n)
  | .const _,k => k (Row.lit 0)
  | .app op a b,k => term a fun u => term b fun v => applyOp op u v k

def Correct (ρ : Val) (k : Continuation) (P : Int → Prop) :=
  ∀ r q, k r = some q → (q.eval ρ ↔ P (r.eval ρ))

theorem applyOp_iff {ρ : Val} {k : Continuation} {P : Int → Prop} (hk : Correct ρ k P)
    (op : Indexed.Op) (a b : Row) (q : QF) (h : applyOp op a b k = some q) :
    q.eval ρ ↔ P (integers.op op (a.eval ρ) (b.eval ρ)) := by
  have comp : 0 ≤ (b.sub a).eval ρ ↔ a.eval ρ ≤ b.eval ρ := by
    rw [Row.eval_sub]; omega
  cases op with
  | min =>
    obtain ⟨p,q',l,r,rfl⟩ := pair_some h
    change _ ↔ P (min (a.eval ρ) (b.eval ρ))
    simp only [branch_iff,comp,hk _ _ l,hk _ _ r]
    split
    · rw [Int.min_eq_left (by assumption)]
    · rw [Int.min_eq_right (by omega)]
  | max =>
    obtain ⟨p,q',l,r,rfl⟩ := pair_some h
    change _ ↔ P (max (a.eval ρ) (b.eval ρ))
    simp only [branch_iff,comp,hk _ _ l,hk _ _ r]
    split
    · rw [Int.max_eq_right (by assumption)]
    · rw [Int.max_eq_left (by omega)]
  | add | sub | mul =>
    simp only [applyOp,Option.bind_eq_some] at h
    obtain ⟨r,e,t⟩ := h
    rw [hk _ _ t,operation_sound e]

theorem term_iff {ρ : Val} (t : Indexed.Num) {k : Continuation} {P : Int → Prop}
    (hk : Correct ρ k P) (q : QF) (h : term t k = some q) :
    q.eval ρ ↔ P (val ρ t) := by
  induction t generalizing k P q with
  | lit n | const n | var n =>
    rw [term] at h
    first
    | rw [hk _ _ h,Row.eval_lit]; rfl
    | rw [hk _ _ h,Row.eval_var]; rfl
  | app op a b ih jh =>
    rw [term] at h
    apply ih (P := fun n => P (integers.op op n (val ρ b))) _ q h
    intro u q' eq
    exact jh (P := fun n => P (integers.op op (u.eval ρ) n))
      (applyOp_iff hk op u) q' eq

end InvarGenT.Linear.Presburger

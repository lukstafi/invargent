import JCA.OneRigidVar.Anchor
import JCA.TreeTest.Bounds

/- Every regular tree language over a nonempty alphabet is definable
   by a single rigid equation. One auxiliary bit tests an arbitrary
   accepting set. No fresh symbol enters the substitution alphabet. -/
namespace JCA.OneRigidVar.Anchor
open Chains TreeTest

variable {C S X : Type} (M : Machine C S) [DecidableEq S] (base : C) (accept : S → Bool)

/-- The first bit test marks a fork whose left child has the pivot
    state. The second passes the child's bit only on rejection. -/
def extend : Machine C (S × Bool) where
  constants := M.constants
  states := M.states.both
  leaf c := (M.leaf c,false)
  fork a b :=
    (M.fork a.1 b.1,decide (a.1 = M.eval (pivot M base)) ^^ (a.2 && !accept b.1))

theorem project (t : Data C) : ((extend M base accept).eval t).1 = M.eval t := by
  induction t with
  | leaf => rfl
  | fork l r ih jh =>
    change M.fork ((extend M base accept).eval l).1 ((extend M base accept).eval r).1 = _
    rw [ih,jh]
    rfl

theorem bit (l r : Data C) :
    ((extend M base accept).eval (.fork l r)).2 =
      (decide (M.eval l = M.eval (pivot M base)) ^^
        (((extend M base accept).eval l).2 && !accept (M.eval r))) := by
  conv => rhs; rw [← project M base accept l,← project M base accept r]
  rfl

theorem clear {t : Data C} (m : t ∈ M.witnesses) :
    ((extend M base accept).eval t).2 = false := by
  induction t with
  | leaf => rfl
  | fork l r ih _ =>
    rw [bit,ih (M.closed_witnesses _ _ m).1]
    simp [absent M base m]

theorem marked : ((extend M base accept).eval (other M base)).2 = true := by
  rw [other,bit,clear M base accept (pivot_mem M base)]
  simp

theorem distinct : normal M base ≠ other M base := by
  intro eq
  have h := clear M base (fun _ => true) (normal_mem M base)
  rw [eq,marked] at h
  contradiction

/-- The two left children have the same original state and opposite
    bits. The right argument erases the difference iff it is accepted. -/
theorem match_iff (x : Data C) :
    (extend M base accept).eval (.fork (normal M base) x) =
      (extend M base accept).eval (.fork (other M base) x) ↔ accept (M.eval x) := by
  rw [Prod.ext_iff,project,project,bit,bit,clear M base accept (normal_mem M base),marked,
    Machine.eval,Machine.eval,normal_eval]
  cases decide (M.eval (other M base) = M.eval (pivot M base)) <;>
    cases h : accept (M.eval x) <;> simp

def wrap (a : Data C) (t : Term C X) : Term C X := .fork (literal a) t

/-- Apply a regular constraint to an arbitrary term. -/
def equation (t : Term C X) :=
  (extend M base accept).compare (wrap (normal M base) t) (wrap (other M base) t)

theorem equation_iff (t : Term C X) (d : X → Data C) :
    (equation M base accept t).Holds d ↔ accept (M.eval (value d t)) := by
  rw [equation,Machine.compare_iff]
  simp only [wrap,value,value_literal]
  exact match_iff ..

theorem states : (extend M base accept).states.items.length = 2 * M.states.items.length := by
  change M.states.both.items.length = _
  unfold Binary.Cover.both
  dsimp only
  induction M.states.items with
  | nil => rfl
  | cons x xs ih => simp [ih,Nat.mul_succ]

theorem rules (t : Term C X) :
    (equation M base accept t).rules.length ≤
      M.constants.items.length + (2 * M.states.items.length)^2 := by
  have h := (extend M base accept).length_rules
  rw [states] at h
  exact h

end JCA.OneRigidVar.Anchor

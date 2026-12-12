import JCA.TreeTest.Rules

/- Compile a requested state into a single rigid equation. Even if
   the state is unreachable, the equation uses no extra constant. -/
namespace JCA.TreeTest
open Chains

variable {C S X : Type}

def literal : Data C → Term C X
  | .leaf c => .leaf (.inl c)
  | .fork u v => .fork (literal u) (literal v)

@[simp] theorem value_literal (d : X → Data C) (t : Data C) : value d (literal t) = t := by
  induction t <;> simp_all [literal,value]

theorem empty_iff (u v : Data C) : Equates [] u v ↔ u = v := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | hyp e he => contradiction
    | symm _ ih => exact ih.symm
    | trans _ _ ih jh => exact ih.trans jh
    | fork _ _ ih jh => rw [ih,jh]
  · rintro rfl
    exact .refl _

private theorem proper (u : Data C) : ∀ v, u ≠ .fork u v := by
  induction u with
  | leaf => intro _ h; contradiction
  | fork l r ih _ => exact fun _ h => ih r (Data.fork.inj h).1

def reject (t : Term C X) : Goal C X := ⟨[],t,.fork t t⟩

@[simp] theorem reject_false (t : Term C X) (d : X → Data C) : ¬(reject t).Holds d :=
  fun h => proper _ _ ((empty_iff ..).mp h)

namespace Machine

variable (M : Machine C S) [DecidableEq S]

def compare (u v : Term C X) : Goal C X := ⟨M.rules,u,v⟩

theorem compare_iff (u v : Term C X) (d : X → Data C) :
    (M.compare u v).Holds d ↔ M.eval (value d u) = M.eval (value d v) :=
  M.equates_iff _ _

def test (a : S) (t : Term C X) : Goal C X :=
  let xs := M.table
  match (pick xs a).map Prod.snd with
  | some r => ⟨M.rulesFrom xs,t,literal r⟩
  | none => reject t

theorem test_eq (a : S) (t : Term C X) : M.test a t =
    match M.representative a with
    | some r => M.compare t (literal r)
    | none => reject t := rfl

/-- No extension of the signature or restriction on substitutions is
    needed. The equation recognizes the requested state on every tree. -/
theorem test_iff (a : S) (t : Term C X) (d : X → Data C) :
    (M.test a t).Holds d ↔ M.eval (value d t) = a := by
  rw [test_eq]
  cases h : M.representative a with
  | some r => rw [M.compare_iff,value_literal,M.eval_representative h]
  | none => simp [M.unreachable h]

end Machine
end JCA.TreeTest

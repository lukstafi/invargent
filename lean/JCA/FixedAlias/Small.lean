import JCA.FixedAlias.Reduction
import JCA.OneRigidVar.Solver
import JCA.Chains.Occurrences

namespace JCA.FixedAlias
open Chains TwoRigid TwoVars.ShortLean
open TinyRigid (Bin Query)
variable {C S : Type} (P : Spec C S)

def Small (H : List (Hyp Unit)) := ∀ e ∈ H, e.1.nodes + e.2.nodes < 6
def flat (H : List (Hyp Unit)) := H.all fun e => decide (e.1 = e.2)

theorem minimal : aliasRule.1.nodes + aliasRule.2.nodes = 6 := rfl

private theorem positive (x : Bin) : 1 ≤ x.nodes := by
  cases x <;> simp [Data.nodes]

private theorem classify (x : Bin) : x = a ∨ x = .fork a a ∨ 5 ≤ x.nodes := by
  cases x with
  | leaf => exact .inl rfl
  | fork l r =>
    cases l with
    | fork u v =>
      have := positive u
      have := positive v
      have := positive r
      simp only [Data.nodes]
      exact .inr (.inr (by omega))
    | leaf =>
      cases r with
      | leaf => exact .inr (.inl rfl)
      | fork u v =>
        have := positive u
        have := positive v
        simp only [Data.nodes]
        exact .inr (.inr (by omega))

theorem trivial {H : List (Hyp Unit)} (h : flat H) {s t : Bin} (e : Equates H s t) : s = t := by
  induction e with
  | refl => rfl
  | hyp _ m => exact of_decide_eq_true (List.all_eq_true.mp h _ m)
  | symm _ ih => exact ih.symm
  | trans _ _ l r => exact l.trans r
  | fork _ _ l r => rw [l,r]

theorem total {H : List (Hyp Unit)} (small : Small H) (h : ¬ flat H) (x : Bin) :
    Equates H x a := by
  have he : ∃ e ∈ H, e.1 ≠ e.2 := by
    simpa [flat,List.all_eq_true] using h
  obtain ⟨⟨l,r⟩,m,n⟩ := he
  have eq : Equates H l r := .hyp (l,r) m
  have sz : l.nodes + r.nodes < 6 := small (l,r) m
  change l ≠ r at n
  have i := positive l
  have j := positive r
  have unit : Equates H (.fork a a) a := by
    rcases classify l with rfl|rfl|k <;> rcases classify r with rfl|rfl|g <;>
      first | exact eq | exact .symm eq | contradiction | omega
  induction x with
  | leaf => exact .refl _
  | fork _ _ l r => exact .trans (.fork l r) unit

open OneRigidVar

def compare (H K : List (Hyp Unit)) (p q : Term Unit Unit) : Bool :=
  if flat H then (goal ⟨[()],by simp⟩ () K p q).choose.isSome else true

/-- Any number of smaller first hypotheses is harmless when the two
    goals each define Y by a term over X. -/
theorem compare_iff (H K : List (Hyp Unit)) (p q : Term Unit Unit) (h : Small H) :
    compare H K p q ↔ ∃ x y, Equates H y (OneRigidVar.inst x p) ∧ Equates K y (OneRigidVar.inst x q) := by
  unfold compare
  split
  · rename_i k
    rw [Recognizer.choose_iff]
    constructor
    · rintro ⟨x,m⟩
      exact ⟨x,_,.refl _,(goal_iff _ _ _ _ _ _).mp m⟩
    · rintro ⟨x,y,l,r⟩
      rw [trivial k l] at r
      exact ⟨x,(goal_iff ..).mpr r⟩
  · rename_i k
    exact ⟨fun _ => ⟨a,_,.trans (total h k (OneRigidVar.inst a q)) (.symm (total h k _)),.refl _⟩,
      fun _ => rfl⟩

def solve (H : Bool → List (Hyp Unit)) (c w : Bin) :=
  let X : Term Unit Unit := .leaf (.inr ())
  compare (H false) (H true) (.fork X X)
    (.fork (TreeTest.literal c) (.fork (TreeTest.literal w) X))

theorem solve_iff (H : Bool → List (Hyp Unit)) (c w : Bin) (h : Small (H false)) :
    solve H c w ↔ Query H c w := by
  simp only [solve]
  rw [compare_iff _ _ _ _ h]
  simp only [OneRigidVar.inst,value,TreeTest.value_literal,Query]

end JCA.FixedAlias

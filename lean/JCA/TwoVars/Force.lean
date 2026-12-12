import JCA.TwoVars.Palette

namespace JCA.TwoVars
open Chains TwoRigid
variable {C S : Type}

open Stacks StackLog
variable {Q A : Type} (M : List (Edge Q A)) (z : Config Q A)
    (P : Spec (Ink M) S) (hv : P.view = view M z)

include hv

theorem palette (i : Hue) (r : Log M) {u : Data (Ink M)}
    (h : Picks P (paint M i r) u) : Over M (fun j => j = i ∨ j = next i) u := by
  induction r generalizing u with
  | leaf c =>
    cases h with
    | leaf b =>
      rw [hv,view,over_paint]
      cases b <;> simp
  | fork _ _ a b =>
    cases h with
    | fork l r => exact ⟨a l,b r⟩

theorem force (i : Hue) (r : Log M) {u : Data (Ink M)}
    (h : Picks P (paint M i r) u) (b : Bool)
    (mono : Over M (· = if b then next i else i) u) :
    u = paint M (if b then next i else i) (StackLog.read M z b r) := by
  induction r generalizing u with
  | leaf c =>
    cases h with
    | leaf d =>
      rw [hv,view,over_paint] at mono
      have eq : d = b := by
        have ne := (distinct i).1
        cases d <;> cases b <;> simp_all [Ne.symm ne]
      subst d
      rw [hv,view,StackLog.read_leaf]
  | fork _ _ a c =>
    cases h with
    | fork l r =>
      rw [StackLog.read_fork,a l mono.1,c r mono.2]
      rfl

theorem choose (b : Bool) (i : Hue) (r : Log M) :
    Picks P (paint M i r) (paint M (if b then next i else i) (StackLog.read M z b r)) := by
  induction r with
  | leaf c =>
    have h := Picks.leaf (P := P) b (.inl (i,c))
    rw [hv] at h
    exact h
  | fork _ _ l r => exact .fork l r

end JCA.TwoVars

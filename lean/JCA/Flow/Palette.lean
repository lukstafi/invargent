import JCA.Flow.Run
import JCA.TwoVars.ShortLean

namespace JCA.Flow
open Chains TwoRigid
variable {C S : Type} (D : Spec C S)

open TwoVars (Hue next Picks distinct unique)

abbrev Ink (C : Type) := (Hue × C) ⊕ Hue
def paint (i : Hue) := inject (fun c : C => Sum.inl (β := Hue) (i,c))

variable (z : Data C)
def endmark : Data (Ink C) := .leaf (.inr 0)

def view (b : Bool) : Ink C → Data (Ink C)
  | .inl (i,c) => paint (if b then next i else i) (D.view b c)
  | .inr i => if b then endmark else .fork (paint i z) endmark

theorem paint_inj {i : Hue} {s t : Data C} (h : paint i s = paint i t) : s = t := by
  induction s generalizing t with
  | leaf a =>
    cases t with
    | leaf => exact congrArg Data.leaf (Prod.mk.inj (Sum.inl.inj (Data.leaf.inj h))).2
    | fork => cases h
  | fork l r hs ht =>
    cases t with
    | leaf => cases h
    | fork => rw [hs (Data.fork.inj h).1,ht (Data.fork.inj h).2]

theorem hue {i j : Hue} {s t : Data C} (h : paint i s = paint j t) : i = j := by
  induction s generalizing t with
  | leaf a =>
    cases t with
    | leaf => exact (Prod.mk.inj (Sum.inl.inj (Data.leaf.inj h))).1
    | fork => cases h
  | fork l r ih =>
    cases t with
    | leaf => cases h
    | fork => exact ih (Data.fork.inj h).1

variable {T : Type} (P : Spec (Ink C) T) (hv : P.view = view D z)
include hv

theorem choose (b : Bool) (i : Hue) (r : Data C) :
    Picks P (paint i r) (paint (if b then next i else i) (D.project b r)) := by
  induction r with
  | leaf c =>
    have h := Picks.leaf (P := P) b (.inl (i,c))
    rw [hv] at h
    exact h
  | fork _ _ l r => exact .fork l r

theorem force (b : Bool) (i : Hue) {r u : Data C}
    (h : Picks P (paint i r) (paint (if b then next i else i) u)) :
    u = D.project b r := by
  induction r generalizing u with
  | leaf c =>
    generalize e : paint (if b then next i else i) u = t at h
    cases h with
    | leaf d =>
      rw [hv,view] at e
      have same := hue e
      have eq : b = d := by
        have ne := (distinct i).1
        cases d <;> cases b <;> simp_all [Ne.symm ne]
      subst d
      exact paint_inj e
  | fork l r ih jh =>
    cases u with
    | leaf => cases h
    | fork s t =>
      cases h with
      | fork x y => rw [ih x,jh y]; rfl

end JCA.Flow

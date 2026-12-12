import JCA.TwoVars.Phase

namespace JCA.TwoVars
open Chains TwoRigid
variable {C S : Type}

open Stacks StackLog
variable {Q A : Type} (M : List (Edge Q A)) (z : Config Q A)

def endmark : Data (Ink M) := .leaf (.inr 0)

def view (b : Bool) : Ink M → Data (Ink M)
  | .inl (i,c) => paint M (if b then next i else i) (image M z b c)
  | .inr i => if b then endmark M else .fork (paint M i (record M z)) (endmark M)

def Over (p : Hue → Prop) : Data (Ink M) → Prop
  | .leaf (.inl (i,_)) => p i
  | .leaf (.inr _) => False
  | .fork s t => Over p s ∧ Over p t

theorem over_paint {p : Hue → Prop} {i : Hue} (t : Log M) :
    Over M p (paint M i t) ↔ p i := by
  induction t with
  | leaf => rfl
  | fork s t hs ht => exact (and_congr hs ht).trans (Iff.of_eq (and_self _))

theorem intersect {p q r : Hue → Prop} {t : Data (Ink M)}
    (h : ∀ i, p i → q i → r i) (u : Over M p t) (v : Over M q t) : Over M r t := by
  induction t with
  | leaf a => cases a with
    | inl x => exact h x.1 u v
    | inr => exact u.elim
  | fork s t a b => exact ⟨a u.1 v.1,b u.2 v.2⟩

theorem paint_inj {i : Hue} {s t : Log M} (h : paint M i s = paint M i t) : s = t := by
  induction s generalizing t with
  | leaf a =>
    cases t with
    | leaf => exact congrArg Data.leaf (Prod.mk.inj (Sum.inl.inj (Data.leaf.inj h))).2
    | fork => cases h
  | fork l r hs ht =>
    cases t with
    | leaf => cases h
    | fork => rw [hs (Data.fork.inj h).1,ht (Data.fork.inj h).2]

theorem distinct (i : Hue) : i ≠ next i ∧ i ≠ next (next i) := by
  unfold next; simp only [ne_eq,Fin.ext_iff]; omega

theorem unique (i j : Hue)
    (a : j = i ∨ j = next i) (b : j = next i ∨ j = next (next i)) : j = next i := by
  rcases a with rfl | e
  · exact b.resolve_right (distinct _).2
  · exact e

end JCA.TwoVars

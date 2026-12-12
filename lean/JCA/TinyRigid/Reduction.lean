import JCA.TinyRigid.Codes
import JCA.RigidCode.Reduction
import JCA.TreeTest.Test
import JCA.Counter.Reduction

namespace JCA.TinyRigid
open Chains
variable {C X I : Type}

open RigidCode (Value Agree)
variable (cs : Binary.Cover C) (a : C)

theorem compatible {H : List (Hyp C)} {x y z w : Value C} (l : Agree H x y) (r : Agree H z w) :
    Agree H (join cs a x z) (join cs a y w) := by
  rcases x with ⟨k,l₁⟩
  rcases y with ⟨k',l₂⟩
  rcases z with ⟨j,r₁⟩
  rcases w with ⟨j',r₂⟩
  obtain ⟨rfl,h⟩ := (show k = k' ∧ Equates H l₁ l₂ from l)
  obtain ⟨rfl,g⟩ := (show j = j' ∧ Equates H r₁ r₂ from r)
  rcases k with (_|_)|_|_ <;> rcases j with (_|_)|_|_ <;>
    first | exact ⟨rfl,.fork h g⟩ | exact ⟨rfl,.refl _⟩

variable [DecidableEq C]

theorem reverse {H : List (Hyp C)} {s t : Bin} (h : Equates (rules cs H) s t) :
    Agree H (read cs a s) (read cs a t) := by
  induction h with
  | refl => exact ⟨rfl,.refl _⟩
  | hyp e mem =>
    obtain ⟨q,h,rfl⟩ := List.mem_map.mp mem
    simp only [decode]
    exact ⟨rfl,.hyp q h⟩
  | symm _ ih => exact ⟨ih.1.symm,.symm ih.2⟩
  | trans _ _ l r => exact ⟨l.1.trans r.1,.trans l.2 r.2⟩
  | fork _ _ l r => exact compatible cs a l r

def Query (H : Bool → List (Hyp C)) (c w : Data C) :=
  ∃ x y, Equates (H false) y (.fork x x) ∧ Equates (H true) y (.fork c (.fork w x))

def Xv : Term C Bool := .leaf (.inr false)
def Yv : Term C Bool := .leaf (.inr true)

def system (H : Bool → List (Hyp C)) (c w : Data C) : System Bool C Bool where
  goals := Counter.pair
  variables := Counter.pair
  constants := cs
  base := a
  rules := H
  lhs _ := Yv
  rhs b := if b then .fork (TreeTest.literal c) (.fork (TreeTest.literal w) Xv)
    else .fork Xv Xv

omit [DecidableEq C] in
theorem query_iff (H : Bool → List (Hyp C)) (c w : Data C) :
    (∃ d, (system cs a H c w).Solves d) ↔ Query H c w := by
  simp only [System.Solves,system,Bool.forall_bool,if_true,Bool.false_eq_true,if_false,
    Xv,Yv,value,TreeTest.value_literal]
  exact ⟨fun ⟨_,h⟩ => ⟨_,_,h⟩,fun ⟨x,y,h⟩ => ⟨fun b => if b then y else x,h⟩⟩

include a in
theorem reduction (H : Bool → List (Hyp C)) (c w : Data C) :
    Query (rules cs ∘ H) (code cs c) (code cs w) ↔ Query H c w := by
  constructor
  · rintro ⟨x,y,h,k⟩
    have l := (reverse cs a (H := H false) h).2
    have r := (reverse cs a (H := H true) k).2
    rw [duplicate] at l
    rw [prepend,prepend] at r
    exact ⟨_,_,l,r⟩
  · rintro ⟨x,y,h,k⟩
    exact ⟨code cs x,code cs y,forward cs h,forward cs k⟩

end JCA.TinyRigid

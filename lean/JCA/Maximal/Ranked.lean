import JCA.Maximal.Check
import JCA.Decision.Signature

namespace JCA.Maximal
open Decision.Syntax Certificate

variable {I X : Type} {n m : Nat} {rank : Fin m → Nat}
  (U : Fin n → Prop) (D C : I → Constraint rank (Fin n))
  (seed : Constraint rank (Fin n ⊕ X))

section Singleton
variable (base : Tree rank) (few : m < 2)
include few

theorem every_row {Y : Type} (E : Constraint rank (Fin n ⊕ Y))
    (g : Fin n → Tree rank) (y : Y → Tree rank) : Holds E (Sum.elim g y) :=
  fun _ _ => unique_tree few _ _

include base

theorem every_valid : Valid U seed :=
  fun _ => ⟨fun _ _ => base,
    ⟨fun _ _ _ => unique_tree few _ _,fun _ _ _ _ _ => rfl⟩,
    fun _ => every_row few seed _ _⟩

theorem every_answers : Answers D C (projects seed) :=
  fun _ => ⟨⟨fun _ => base,⟨fun _ => base,every_row few seed _ _⟩,
    fun _ _ => unique_tree few _ _⟩,fun _ _ _ _ _ => unique_tree few _ _⟩

theorem trivial_max : Solutions U D C (projects seed) [[]] := by
  let E : Presentation rank n := []
  have v := every_valid U E base few
  have top (g : Fin n → Tree rank) : projects E g := ⟨fun _ => base,every_row few E _ _⟩
  constructor
  · constructor
    · intro p mem
      cases List.mem_singleton.mp mem
      exact ⟨⟨⟨Nat,E,rfl,v⟩,every_answers D C E base few⟩,fun g _ => top g⟩
    · exact fun _ _ _ => ⟨_,.head _,fun g _ => top g⟩
    · simp
  · intro p m; cases List.mem_singleton.mp m; exact v

end Singleton

variable [DecidableEq X] [DecidablePred U] (rows : List I) (base : Tree rank)

/-- Uniform interface for finite signatures including the one-element
    algebra. The caller needs only a ground tree and the finite row list. -/
def ranked : Option (List (Presentation rank n)) :=
  if m < 2 then some [[]] else checked U rows D C base seed

theorem ranked_iff (all : ∀ i, i ∈ rows) :
    (ranked U D C seed rows base).isSome = true ↔
      Valid U seed ∧ Answers D C (projects seed) := by
  unfold ranked
  split
  · rename_i few
    exact ⟨fun _ => ⟨every_valid U seed base few,
      every_answers D C seed base few⟩,fun _ => rfl⟩
  · rename_i many
    exact checked_iff U rows D C base seed (alphabet base many) all

theorem ranked_spec (all : ∀ i, i ∈ rows) {result}
    (ok : ranked U D C seed rows base = some result) :
    result ≠ [] ∧ Solutions U D C (projects seed) result := by
  unfold ranked at ok
  split at ok
  · rename_i few
    cases ok
    exact ⟨by simp,trivial_max U D C seed base few⟩
  · rename_i many
    exact checked_spec U rows D C base seed (alphabet base many) all ok

end JCA.Maximal

import JCA.RationalMGU.Solution
import JCA.RationalMGU.Equations

namespace JCA.Rational
variable {S X B : Type} {rank : S → Nat} {E : Constraint rank (X ⊕ B)}

theorem projects_iff (v : X → Tree rank) :
    projects E v ↔ ∃ θ, Holds E θ ∧ ∀ x, v x = θ (.inl x) := by
  constructor
  · rintro ⟨b,h⟩
    exact ⟨Sum.elim v b,h,fun _ => rfl⟩
  · rintro ⟨θ,h,eq⟩
    have same : Sum.elim v (fun b => θ (.inr b)) = θ := by
      funext w
      cases w with
      | inl x => exact eq x
      | inr => rfl
    exact ⟨_,by rw [same]; exact h⟩

open Closure

/-- Most general presentation on the public coordinates. Private
    names need no finiteness or decidable equality hypothesis.
    Each state is a congruence class of written terms, and the state
    list has one entry per occurrence plus the public roster. -/
theorem present_with_size (roster : List X) (cover : ∀ x, x ∈ roster)
    {v : X → Tree rank} (h : projects E v) :
    ∃ (I : Type) (P : Presentation rank X I I),
      P.states.length = (written E (roster.map Sum.inl)).length ∧
      ∀ w, projects E w ↔ Inst P w := by
  let xs : List (X ⊕ B) := roster.map Sum.inl
  have mem (x : X) : Sum.inl x ∈ xs := List.mem_map.mpr ⟨x,cover x,rfl⟩
  obtain ⟨b,sat⟩ := h
  refine ⟨_,Closure.graph E xs Sum.inl mem,length E xs,?_⟩
  intro w
  exact (projects_iff w).trans (projected E xs Sum.inl mem sat w)

theorem present_of_sat (roster : List X) (cover : ∀ x, x ∈ roster)
    {v : X → Tree rank} (h : projects E v) :
    ∃ (I : Type) (P : Presentation rank X I I), ∀ w, projects E w ↔ Inst P w := by
  obtain ⟨I,P,_,eq⟩ := present_with_size roster cover h
  exact ⟨I,P,eq⟩

end JCA.Rational

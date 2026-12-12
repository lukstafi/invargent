import JCA.PurePin.Interval

namespace JCA.PurePin
open Pattern Partition LinearExamples
open GroundPin renaming Alphabet → Kit
variable {S H : Type} {rank : S → Nat}

variable {X : Type} {h : X → Nat} {D C : Edges X}
    {xs : List X} (all : ∀ x, x ∈ xs)

open Compress
include all

theorem normalize (yes : Placement D C h) :
    ∃ s, Equal D s ∧ Equal C s ∧ Forces D C (label h s) ∧
      ∀ x, label h s x ≤ (xs.map h).sum := by
  obtain ⟨s,d,c,force⟩ := yes
  let ts := events xs h s
  let f := before ts
  have same : label h (f ∘ s) = f ∘ label h s := funext fun x => (keep (all x) h s).symm
  refine ⟨f ∘ s,fun e m => congrArg f (d e m),fun e m => congrArg f (c e m),?_⟩
  rw [same]
  exact ⟨force.map f,fun x => Nat.le_trans (List.length_filter_le _ _) (budget xs h s)⟩

theorem finite (A : Kit rank) : Problem A D C h ↔
    ∃ s, Equal D s ∧ Equal C s ∧ Forces D C (label h s) ∧
      ∀ x, s x ≤ (xs.map h).sum := by
  rw [criterion A all]
  constructor
  · intro yes
    obtain ⟨s,d,c,f,b⟩ := normalize all yes
    exact ⟨s,d,c,f,fun x => Nat.le_trans (Nat.le_add_left ..) (b x)⟩
  · rintro ⟨s,d,c,f,_⟩
    exact ⟨s,d,c,f⟩

/-- The solution uses one variable per distinct translated height
    and exactly the constructors written in the sample. -/
theorem canonical (A : Kit rank) (yes : Problem A D C h) :
    ∃ s, (∀ x, label h s x ≤ (xs.map h).sum) ∧ Answer A D C h (plan A h s) := by
  obtain ⟨s,d,c,f,b⟩ := normalize all (translate all yes)
  exact ⟨s,b,fun _ => ⟨low A all h d,relevance A d c f⟩,high A h s⟩

end JCA.PurePin

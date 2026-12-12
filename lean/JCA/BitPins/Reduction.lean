import JCA.BitPins.Size

namespace JCA.BitPins
open Pattern LinearExamples
open Partition (Instance names)
variable {S : Type} {rank : S → Nat} (M : Markers rank) (R : Instance)

/-- The first tuple is complete. Every other tuple pins exactly the
    inputs and leaves each output as a separate blank. -/
structure RestrictedInput : Prop where
  variables : ∀ e ∈ R.D rank ++ R.C rank, ∃ x y, e = ⟨hole x,hole y⟩
  length : (samples M R).length = depth R.inputs.length + 1
  linear : Independent (coords R.width).items (samples M R)
  first : (samples M R).head? = some (complete M R)
  ground : ∀ e ∈ samples M R, ∀ x, e x = hole x ∨ ∃ u, e x = lift (M.pin u)
  fixes : ∀ e ∈ (samples M R).tail, ∀ x, R.U x → ∃ u, e x = lift (M.pin u)
  free : ∀ e ∈ (samples M R).tail, ∀ x, ¬R.U x → e x = hole x

theorem restrictions : RestrictedInput M R := by
  refine ⟨fun e h => R.no_symbols rank (List.mem_append.mp h),sample_count M R,
    independent M R,rfl,partial_ground M R,?_,?_⟩
  · intro e h
    exact pins_only M R e (.tail _ h)
  · intro e h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact test_output M R i

variable {R} (promise : R.Three)
include promise

/-- The ordinary, unquantified problem with independent examples
    already encodes the full promised 3-Partition problem. -/
theorem lower :
    (Plain (R.D rank) (R.C rank) (samples M R) ↔ R.Triples) ∧
    RestrictedInput M R ∧ size M R ≤ 16*(rank M.b+4)*(unary R+1)^2 :=
  ⟨triples M promise,restrictions M R,degree M promise⟩

theorem all_existential :
    Prefix (fun _ => False) (R.D rank) (R.C rank) (samples M R) ↔ R.Triples :=
  (plain_iff M.alphabet _ _ _).symm.trans (triples M promise)

omit promise in
theorem every_signature (A : Alphabet rank) : ∃ M : Markers rank, ∀ R : Instance, R.Three →
    (Plain (R.D rank) (R.C rank) (samples M R) ↔ R.Triples) ∧
    RestrictedInput M R ∧ size M R ≤ 16*(rank M.b+4)*(unary R+1)^2 := by
  obtain ⟨chosen⟩ := available A
  exact ⟨chosen,fun _ h => lower chosen h⟩

end JCA.BitPins

import JCA.SampleDAG.Validate

namespace JCA.SampleDAG
open LinearExamples
open Certificate (names)
open DAG (Mask Problem Bits universal)
variable {X : Type} [DecidableEq X] {q n w r l : Nat} {rank : Fin q → Nat}

theorem bounded_validation (arity : ∀ g, rank g ≤ r) (u : Mask n)
    {Q : Problem rank n w} {rows : List (Sample rank n)} (h : q + size Q rows r ≤ l) :
    (∀ s, (validate arity u Q rows s).2 ≤ checkedBound 1 * (l+1)^73) ∧
    (independent rows ∧ Admits u Q rows r ↔
      ∃ s : Bits, s.length ≤ bitBound 1 * (l+1)^19 ∧ (validate arity u Q rows s).1) := by
  refine ⟨validated_work arity u Q rows h,?_⟩
  rw [(bounded_tapes arity u h).2]
  simp only [validated]
  constructor
  · rintro ⟨ind,⟨s,len,ok⟩⟩
    exact ⟨s,len,ind,ok⟩
  · rintro ⟨s,len,ind,ok⟩
    exact ⟨ind,⟨s,len,ok⟩⟩

/-- Accept exactly the linear, solvable inputs, with no linearity
    hypothesis on the supplied examples. Encoding the written input
    is separate from checking the tape against its typed tables. -/
theorem prefix_classifier (A : Alphabet rank) (arity : ∀ g, rank g ≤ r)
    (U : Fin n → Prop) [DecidablePred U] (D C : Constraint rank (Fin n))
    (es : Samples rank (Fin n) X) :
    let test := validate arity (DAG.mask U) (question D C) (es.map encode)
    let l := q + writtenSize D C es r
    (∀ s, (test s).2 ≤ checkedBound 1 * (l+1)^73) ∧
    (Independent (names n) es ∧ Prefix U D C es ↔
      ∃ s : Bits, s.length ≤ bitBound 1 * (l+1)^19 ∧ (test s).1) := by
  intro test l
  obtain ⟨cost,iff⟩ :=
    bounded_validation arity (DAG.mask U) (Nat.add_le_add_left (input_le D C es r) q)
  refine ⟨cost,Iff.trans ?_ iff⟩
  rw [independent_encode]
  exact and_congr_right (raw_certificate A arity U D C)

theorem plain_classifier (A : Alphabet rank) (arity : ∀ g, rank g ≤ r)
    (D C : Constraint rank (Fin n)) (es : Samples rank (Fin n) X) :
    let test := validate arity (DAG.mask (fun _ => False)) (question D C) (es.map encode)
    let l := q + writtenSize D C es r
    (∀ s, (test s).2 ≤ checkedBound 1 * (l+1)^73) ∧
    (Independent (names n) es ∧ Plain D C es ↔
      ∃ s : Bits, s.length ≤ bitBound 1 * (l+1)^19 ∧ (test s).1) := by
  rw [plain_iff A]
  exact prefix_classifier A arity _ D C es

end JCA.SampleDAG

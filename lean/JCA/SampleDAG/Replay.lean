import JCA.SampleDAG.BitDegree

namespace JCA.SampleDAG
open LinearExamples
open Certificate (names)
open DAG (Mask Problem Bits universal)

variable {X : Type} [DecidableEq X] {q n w r l : Nat} {rank : Fin q → Nat}
    {Q : Problem rank n w} {D C : Constraint rank (Fin n)}
    {es : Samples rank (Fin n) X}

/-- All tapes are charged, including malformed and oversized ones.
    A successful tape is short. -/
theorem bounded_tapes (arity : ∀ g, rank g ≤ r) (u : Mask n)
    {rows : List (Sample rank n)} (h : q + size Q rows r ≤ l) :
    (∀ s, (replay arity u Q rows s).2 ≤ tapeBound 1 * (l+1)^73) ∧
    (Admits u Q rows r ↔ ∃ s : Bits, s.length ≤ bitBound 1 * (l+1)^19 ∧
      (replay arity u Q rows s).1) := by
  refine ⟨replay_work arity u h,?_⟩
  rw [tape_iff arity]
  constructor
  · rintro ⟨s,yes⟩
    have ok : (replay arity u Q rows s).1 := (replay_result ..).trans yes
    exact ⟨s,accepted_bits arity h ok,ok⟩
  · rintro ⟨s,_,ok⟩
    exact ⟨s,(replay_result ..).symm.trans ok⟩

theorem bit_verifier (A : Alphabet rank) (arity : ∀ g, rank g ≤ r)
    (u : Mask n) (rep : Q.Represents D C) (nd : Independent (names n) es) :
    let rows := es.map encode
    let l := q + size Q rows r
    (∀ s, (replay arity u Q rows s).2 ≤ tapeBound 1 * (l+1)^73) ∧
    (Prefix (universal u) D C es ↔ ∃ s : Bits, s.length ≤ bitBound 1 * (l+1)^19 ∧
      (replay arity u Q rows s).1) := by
  intro rows l
  rw [certificate A arity u rep nd]
  exact bounded_tapes arity u (Nat.le_refl _)

theorem raw_bit_verifier (A : Alphabet rank) (arity : ∀ g, rank g ≤ r)
    (U : Fin n → Prop) [DecidablePred U] (D C : Constraint rank (Fin n))
    (nd : Independent (names n) es) :
    let test := replay arity (DAG.mask U) (question D C) (es.map encode)
    let l := q + writtenSize D C es r
    (∀ s, (test s).2 ≤ tapeBound 1 * (l+1)^73) ∧
    (Prefix U D C es ↔ ∃ s : Bits, s.length ≤ bitBound 1 * (l+1)^19 ∧ (test s).1) := by
  intro test l
  rw [raw_certificate A arity U D C nd]
  exact bounded_tapes arity (DAG.mask U) (Nat.add_le_add_left (input_le ..) q)

theorem plain_bit_verifier (A : Alphabet rank) (arity : ∀ g, rank g ≤ r)
    (D C : Constraint rank (Fin n)) (nd : Independent (names n) es) :
    let test := replay arity (DAG.mask (fun _ => False)) (question D C) (es.map encode)
    let l := q + writtenSize D C es r
    (∀ s, (test s).2 ≤ tapeBound 1 * (l+1)^73) ∧
    (Plain D C es ↔ ∃ s : Bits, s.length ≤ bitBound 1 * (l+1)^19 ∧ (test s).1) := by
  rw [plain_iff A]
  exact raw_bit_verifier A arity _ D C nd

end JCA.SampleDAG

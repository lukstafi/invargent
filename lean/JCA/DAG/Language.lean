import JCA.DAG.Machine

namespace JCA.DAG
open Certificate
variable {q n m r : Nat} {rank : Fin q → Nat} {D C : Constraint rank (Fin n)}

/-- Membership requires a well-formed DAG representation of an instance
    with an answer. In particular, an unused cycle is disqualifying. -/
def Language (rank : Fin q → Nat) (source : Bits) : Prop :=
  ∃ I : Instance rank, source = (instanceCodec rank).pack I ∧
    ∃ D C, I.P.Represents D C ∧
      HasPrefixAnswer (universal I.u) (fun _ : Unit => D) (fun _ => C)

theorem language_iff (A : Alphabet rank) (arity : ∀ g, rank g ≤ r) (s : Bits) :
    Language rank s ↔
      ∃ w : Bits, w.length ≤ bitPolynomial (q + r + s.length) ∧ machine rank r s w := by
  constructor
  · rintro ⟨I,rfl,D,C,dp,ans⟩
    obtain ⟨w,_,checked⟩ := (bit_certificate A I.u dp arity).mp ans
    have ok := (machine_pack arity I w).mpr checked
    exact ⟨w,machine_size arity ok,ok⟩
  · rintro ⟨w,_,ok⟩
    obtain ⟨I,e,h⟩ := (machine_iff arity s w).mp ok
    obtain ⟨_,_,test⟩ := (bitCheck_iff ..).mp h
    obtain ⟨D,C,_,rep,_⟩ := (check_raw A _ _ _).mp test
    exact ⟨I,e,D,C,rep,check_sound A rep test⟩

theorem Problem.Represents.unique {P : Problem rank n m}
    {D' C' : Constraint rank (Fin n)} (A : Alphabet rank)
    (h : P.Represents D C) (e : P.Represents D' C') : D = D' ∧ C = C' := by
  obtain ⟨t,f,rfl,rfl⟩ := h
  obtain ⟨u,g,rfl,rfl⟩ := e
  rw [f.unique A g]
  exact ⟨rfl,rfl⟩

theorem language_pack (A : Alphabet rank) (I : Instance rank)
    {D C : Constraint rank (Fin I.n)} (rep : I.P.Represents D C) :
    Language rank ((instanceCodec rank).pack I) ↔
      HasPrefixAnswer (universal I.u) (fun _ : Unit => D) (fun _ => C) := by
  constructor
  · rintro ⟨J,e,D',C',dp,ans⟩
    have same := ((instanceCodec rank).exactly_iff ..).mpr e
    rw [((instanceCodec rank).exactly_iff _ I).mpr rfl] at same
    cases same
    obtain ⟨rfl,rfl⟩ := rep.unique A dp
    exact ans
  · intro ans; exact ⟨I,rfl,D,C,rep,ans⟩

def instanceOf (U : Fin n → Prop) [DecidablePred U] (D C : Constraint rank (Fin n)) :
    Instance rank :=
  ⟨n,_,mask U,encodeProblem (Decision.written D C)⟩

def sourceOf (U : Fin n → Prop) [DecidablePred U] (D C : Constraint rank (Fin n)) : Bits :=
  (instanceCodec rank).pack (instanceOf U D C)

theorem Problem.Represents.lengths {P : Problem rank n m} (h : P.Represents D C) :
    P.assumptions.length = D.length ∧ P.goals.length = C.length := by
  obtain ⟨_,_,rfl,rfl⟩ := h
  simp [readEdges]

theorem source_size (arity : ∀ g, rank g ≤ r) (U : Fin n → Prop) [DecidablePred U]
    (D C : Constraint rank (Fin n)) :
    (sourceOf U D C).length ≤
      inputBits q n (Decision.written D C).nodes.length D.length C.length r := by
  have h := (instance_bounds rank arity (instanceOf U D C)).2
  obtain ⟨ds,cs⟩ := (represents_encode (Decision.written D C)).lengths
  simpa only [instanceOf,ds,cs] using h

/-- Starting directly from a quantified implication, the verifier gets
    only the source bits and the certificate bits. -/
theorem raw_machine (A : Alphabet rank) (arity : ∀ g, rank g ≤ r)
    (U : Fin n → Prop) [DecidablePred U] (D C : Constraint rank (Fin n)) :
    HasPrefixAnswer U (fun _ : Unit => D) (fun _ => C) ↔
      ∃ w : Bits, w.length ≤ bitPolynomial (q + r + (sourceOf U D C).length) ∧
        machine rank r (sourceOf U D C) w := by
  rw [← language_iff A arity]
  have same := language_pack A (instanceOf U D C) (D := D) (C := C)
    (represents_encode (Decision.written D C))
  simpa only [sourceOf,instanceOf,universal_mask] using same.symm

end JCA.DAG

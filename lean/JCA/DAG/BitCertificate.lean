import JCA.DAG.Certificate
import JCA.DAG.Wire

namespace JCA.DAG
open Certificate
variable {q n m K r : Nat} {rank : Fin q → Nat} {D C : Constraint rank (Fin n)}

/-- Check an untrusted bitstring for a typed problem. The first field
    limits the allocation of the strategy. Reject trailing bits. -/
def bitCheck (u : Mask n) (P : Problem rank n m) (K : Nat) (s : Bits) : Bool :=
  match (candidate rank n K).read s with
  | some (B,[]) => check u P B.2
  | _ => false

theorem bitCheck_iff (u : Mask n) (P : Problem rank n m) (K : Nat) (s : Bits) :
    bitCheck u P K s ↔
      ∃ B : Candidate rank n K, s = (candidate rank n K).pack B ∧ check u P B.2 := by
  constructor
  · unfold bitCheck
    split
    · rename_i B h
      intro test
      exact ⟨B,by simpa using ((candidate rank n K).spec ..).mp h,test⟩
    · simp
  · rintro ⟨B,rfl,test⟩
    have e := ((candidate rank n K).spec _ B []).mpr (List.append_nil _).symm
    simp [bitCheck,e,test]

theorem bitCheck_size (arity : ∀ g, rank g ≤ r) {u : Mask n} {P : Problem rank n m}
    {s : Bits} (ok : bitCheck u P K s) : s.length ≤ maxBits q n K r := by
  obtain ⟨B,rfl,_⟩ := (bitCheck_iff ..).mp ok
  exact candidate_size rank arity B

theorem bitCheck_sound (A : Alphabet rank) {u : Mask n} {P : Problem rank n m}
    (dp : P.Represents D C) {s : Bits} (ok : bitCheck u P K s) :
    HasPrefixAnswer (universal u) (fun _ : Unit => D) (fun _ => C) := by
  obtain ⟨_,_,test⟩ := (bitCheck_iff ..).mp ok
  exact check_sound A dp test

/-- Raw prefix semantics and a bounded bit certificate are equivalent.
    The problem may already be supplied as a shared input graph. -/
theorem bit_certificate (A : Alphabet rank) (u : Mask n) {P : Problem rank n m}
    (dp : P.Represents D C) (arity : ∀ g, rank g ≤ r) :
    HasPrefixAnswer (universal u) (fun _ : Unit => D) (fun _ => C) ↔
      ∃ s : Bits, s.length ≤ maxBits q n (certificateBound n m r) r ∧
        bitCheck u P (certificateBound n m r) s := by
  constructor
  · intro h
    obtain ⟨k,le,B,ok⟩ := (certificate A u dp arity).mp h
    let W : Candidate rank n (certificateBound n m r) := ⟨⟨k,Nat.lt_succ_of_le le⟩,B⟩
    exact ⟨_,candidate_size rank arity W,(bitCheck_iff ..).mpr ⟨W,rfl,ok⟩⟩
  · rintro ⟨_,_,ok⟩; exact bitCheck_sound A dp ok

end JCA.DAG

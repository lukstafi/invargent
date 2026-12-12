import JCA.Constants.Search
import JCA.Constants.Distinct
import JCA.Constants.Relations

namespace JCA.Constants
open Pattern Colouring

variable {S I : Type} {rank : S → Nat} {n : Nat} [DecidableEq S]

abbrev Candidate (rank : S → Nat) (n : Nat) := Fin n → Pattern rank (Fin n)

/-- Substitute the left tuple in every entry of the right tuple and
    test for syntactic equality with the left tuple. -/
def included (P Q : Candidate rank n) : Bool :=
  let _ := Decision.termEq (rank := rank) (X := Fin n)
  (indices n).all fun i => decide (P i = (Q i).sub P)

theorem included_iff (only : ∀ s, rank s = 0) (A : Alphabet rank)
    {U : Fin n → Prop} {P Q : Candidate rank n} (q : Canonical U Q) :
    included P Q ↔ Included (inst P) (inst Q) := by
  rw [Included,← below_iff only A q]
  simp [included,List.all_eq_true,Below]

variable (only : ∀ s, rank s = 0) (letters : List S)
    (U : Fin n → Prop) [DecidablePred U] (is : List I)
    (D C : I → Constraint rank (Fin n))

def accepted := (pool only letters U).filter (Decision.verifyRows U is D C)

theorem distinct_accepted (full : ∀ s, s ∈ letters) (A : Alphabet rank)
    (unique : letters.Nodup) : ((accepted only letters U is D C).map inst).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.filter _
    (List.pairwise_map.mp (distinct_relations only letters U unique full A)))

variable (full : ∀ s, s ∈ letters) (cover : ∀ i, i ∈ is) (A : Alphabet rank)

include full cover A

theorem accepted_iff {P} :
    P ∈ accepted only letters U is D C ↔ Canonical U P ∧ Solution U D C (inst P) := by
  rw [accepted,List.mem_filter,mem_pool _ _ _ full,Decision.verify_rows _ _ _ _ cover A]
  constructor
  · rintro ⟨can,fresh,good⟩
    exact ⟨can,(solution_iff _ _ _ _ A).mpr ⟨⟨_,P,fresh,rfl⟩,good⟩⟩
  · rintro ⟨can,_,good⟩
    exact ⟨can,canonical_fresh only can,good⟩

/-- Every valid answer presentation, with any auxiliary type, has
    exactly the same projection as an accepted canonical tuple. -/
theorem solutions (R : Relation rank (Fin n)) :
    R ∈ (accepted only letters U is D C).map inst ↔ Solution U D C R := by
  constructor
  · intro mem
    obtain ⟨P,h,rfl⟩ := List.mem_map.mp mem
    exact ((accepted_iff only letters U is D C full cover A).mp h).2
  · intro ok
    obtain ⟨⟨_,P,fresh,rfl⟩,_⟩ := (solution_iff _ _ _ _ A).mp ok
    obtain ⟨Q,q,eq⟩ := normalize only A.base fresh
    exact List.mem_map.mpr ⟨Q,(accepted_iff only letters U is D C full cover A).mpr
      ⟨q,eq.symm ▸ ok⟩,eq⟩

theorem accepted_answers {P} (p : P ∈ accepted only letters U is D C) :
    Valid U (emit P) ∧ Answers D C (projects (emit P)) ∧ projects (emit P) = inst P := by
  obtain ⟨can,_,good⟩ := (accepted_iff only letters U is D C full cover A).mp p
  have eq := (emit_exact P only can).eq
  exact ⟨emit_valid P only A.base can,eq.symm ▸ good,eq⟩

end JCA.Constants

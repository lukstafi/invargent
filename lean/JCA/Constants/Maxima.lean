import JCA.Constants.Rank
import JCA.Constants.Solutions

namespace JCA.Constants
open Pattern

variable {S I : Type} {rank : S → Nat} {n : Nat} [DecidableEq S]
    (only : ∀ s, rank s = 0) (letters : List S)
    (U : Fin n → Prop) [DecidablePred U] (is : List I)
    (D C : I → Constraint rank (Fin n))

def maxima :=
  let xs := accepted only letters U is D C
  xs.filter fun P => xs.all fun Q => !included P Q || included Q P

/-- The supplied lower bound can be any tuple. It need not itself
    solve the input or use canonical names. -/
def above (P : Candidate rank n) :=
  (maxima only letters U is D C).filter (included P)

variable (full : ∀ s, s ∈ letters) (cover : ∀ i, i ∈ is) (A : Alphabet rank)
include full cover A

theorem mem_maxima {P : Candidate rank n} :
    P ∈ maxima only letters U is D C ↔ Canonical U P ∧ Maximal U D C (inst P) := by
  rw [maxima,List.mem_filter,List.all_eq_true]
  have ok {Q : Candidate rank n} := accepted_iff only letters U is D C full cover A (P := Q)
  constructor
  · rintro ⟨hp,h⟩
    obtain ⟨p,sol⟩ := ok.mp hp
    refine ⟨p,sol,?_⟩
    intro T good sub
    obtain ⟨Q,hq,rfl⟩ := List.mem_map.mp ((solutions only letters U is D C full cover A _).mpr good)
    have le := (included_iff only A (ok.mp hq).1).mpr sub
    have back : included Q P := by simpa [le] using h Q hq
    exact ((included_iff only A p).mp back).eq sub
  · rintro ⟨p,sol,max⟩
    refine ⟨ok.mpr ⟨p,sol⟩,?_⟩
    intro Q hq
    obtain ⟨q,good⟩ := ok.mp hq
    by_cases le : included P Q
    · have eq := max _ good ((included_iff only A q).mp le)
      have back := (included_iff only A p (P := Q)).mpr (fun _ => eq ▸ id)
      simp [back]
    · simp [le]

theorem maximal_relations (R : Relation rank (Fin n)) :
    R ∈ (maxima only letters U is D C).map inst ↔ Maximal U D C R := by
  constructor
  · intro h
    obtain ⟨P,hp,rfl⟩ := List.mem_map.mp h
    exact ((mem_maxima only letters U is D C full cover A).mp hp).2
  · intro max
    obtain ⟨Q,hq,rfl⟩ := List.mem_map.mp
      ((solutions only letters U is D C full cover A _).mpr max.1)
    have q := ((accepted_iff only letters U is D C full cover A).mp hq).1
    exact List.mem_map.mpr ⟨_,(mem_maxima only letters U is D C full cover A).mpr ⟨q,max⟩,rfl⟩

theorem mem_above (P : Candidate rank n) (R : Relation rank (Fin n)) :
    R ∈ (above only letters U is D C P).map inst ↔
      Maximal U D C R ∧ Included (inst P) R := by
  have spec := maximal_relations only letters U is D C full cover A R
  rw [← spec,above,List.mem_map,List.mem_map]
  constructor
  · rintro ⟨Q,hq,rfl⟩
    obtain ⟨mem,le⟩ := List.mem_filter.mp hq
    have q := ((mem_maxima only letters U is D C full cover A).mp mem).1
    exact ⟨⟨Q,mem,rfl⟩,(included_iff only A q).mp le⟩
  · rintro ⟨⟨Q,mem,rfl⟩,le⟩
    have q := ((mem_maxima only letters U is D C full cover A).mp mem).1
    exact ⟨Q,List.mem_filter.mpr ⟨mem,(included_iff only A q).mpr le⟩,rfl⟩

theorem maximal_extension {R : Relation rank (Fin n)} (sol : Solution U D C R) :
    ∃ Q ∈ maxima only letters U is D C, Included R (inst Q) := by
  obtain ⟨P,hp,rfl⟩ := List.mem_map.mp
    ((solutions only letters U is D C full cover A _).mpr sol)
  clear sol
  induction P using WellFounded.induction
      (measure (fun P : Candidate rank n => (emit P).length)).wf with
  | h P ih =>
    obtain ⟨p,good⟩ := (accepted_iff only letters U is D C full cover A).mp hp
    by_cases max : Maximal U D C (inst P)
    · exact ⟨P,(mem_maxima only letters U is D C full cover A).mpr ⟨p,max⟩,fun _ => id⟩
    have larger : ∃ T, Solution U D C T ∧ Included (inst P) T ∧ T ≠ inst P := by
      apply Classical.byContradiction
      intro bad
      exact max ⟨good,fun T t le => Classical.byContradiction fun ne => bad ⟨T,t,le,ne⟩⟩
    obtain ⟨T,t,le,ne⟩ := larger
    obtain ⟨Q,hq,rfl⟩ := List.mem_map.mp
      ((solutions only letters U is D C full cover A _).mpr t)
    have q := ((accepted_iff only letters U is D C full cover A).mp hq).1
    obtain ⟨L,hl,sub⟩ := ih Q (strict_rank only A p q le ne) hq
    exact ⟨L,hl,fun g x => sub g (le g x)⟩

theorem above_exists {P : Candidate rank n} (good : Solution U D C (inst P)) :
    ∃ Q ∈ above only letters U is D C P, Valid U (emit Q) ∧
      Answers D C (projects (emit Q)) ∧ Included (inst P) (projects (emit Q)) := by
  obtain ⟨Q,hq,le⟩ := maximal_extension only letters U is D C full cover A good
  have q := ((mem_maxima only letters U is D C full cover A).mp hq).1
  have hit := List.mem_filter.mpr ⟨hq,(included_iff only A q).mpr le⟩
  obtain ⟨v,a,eq⟩ := accepted_answers only letters U is D C full cover A
    (List.mem_filter.mp hq).1
  exact ⟨Q,hit,v,a,eq.symm ▸ le⟩

end JCA.Constants

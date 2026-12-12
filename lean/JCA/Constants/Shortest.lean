import JCA.Constants.Maxima

namespace JCA.Constants

variable {S I : Type} {rank : S → Nat} {n : Nat}

/-- Take the first tuple minimizing the number of emitted equations. -/
def shortestIn (xs : List (Candidate rank n)) :=
  match (xs.map (fun P => (constrained P).length)).min? with
  | none => none
  | some c => xs.find? fun P => (constrained P).length == c

private theorem minimum {xs : List Nat} {c} (h : xs.min? = some c) :
    c ∈ xs ∧ ∀ d ∈ xs, c ≤ d :=
  (List.min?_eq_some_iff Nat.le_refl (by intro a b; omega)
    (by intro a b c; omega)).mp h

theorem shortest_none (xs : List (Candidate rank n)) :
    shortestIn xs = none ↔ xs = [] := by
  constructor
  · intro h
    unfold shortestIn at h
    split at h
    · rename_i none
      exact List.map_eq_nil_iff.mp (List.min?_eq_none_iff.mp none)
    · rename_i c some
      obtain ⟨P,mem,hit⟩ := List.mem_map.mp (minimum some).1
      exact (List.find?_eq_none.mp h P mem (beq_iff_eq.mpr hit)).elim
  · rintro rfl
    rfl

theorem shortest_spec {xs : List (Candidate rank n)} {P} (hit : shortestIn xs = some P) :
    P ∈ xs ∧ ∀ Q ∈ xs, (emit P).length ≤ (emit Q).length := by
  unfold shortestIn at hit
  split at hit
  · contradiction
  · rename_i c some
    refine ⟨List.mem_of_find?_eq_some hit,?_⟩
    intro Q mem
    have eq := List.find?_some hit
    change ((constrained P).length == c) = true at eq
    rw [emit_length,emit_length,beq_iff_eq.mp eq]
    exact (minimum some).2 _ (List.mem_map.mpr ⟨Q,mem,rfl⟩)

variable [DecidableEq S] (only : ∀ s, rank s = 0) (letters : List S)
    (U : Fin n → Prop) [DecidablePred U] (is : List I)
    (D C : I → Constraint rank (Fin n))

def shortest := shortestIn (accepted only letters U is D C)

variable (full : ∀ s, s ∈ letters) (cover : ∀ i, i ∈ is) (A : Alphabet rank)
include full cover A

theorem shortest_iff :
    (shortest only letters U is D C).isSome ↔ HasPrefixAnswer U D C := by
  constructor
  · intro yes
    obtain ⟨P,h⟩ := Option.isSome_iff_exists.mp yes
    obtain ⟨v,ok,_⟩ := accepted_answers only letters U is D C full cover A (shortest_spec h).1
    exact ⟨_,_,v,ok⟩
  · intro yes
    obtain ⟨R,sol⟩ := (exists_solution ..).mpr yes
    have mem := (solutions only letters U is D C full cover A R).mpr sol
    cases h : shortest only letters U is D C with
    | some => rfl
    | none => simp [(shortest_none _).mp h] at mem

theorem shortest_maximal {P} (hit : shortest only letters U is D C = some P) :
    Maximal U D C (inst P) := by
  obtain ⟨hp,small⟩ := shortest_spec hit
  obtain ⟨p,sol⟩ := (accepted_iff only letters U is D C full cover A).mp hp
  refine ⟨sol,?_⟩
  intro R good le
  obtain ⟨Q,hq,rfl⟩ := List.mem_map.mp ((solutions only letters U is D C full cover A _).mpr good)
  have q := ((accepted_iff only letters U is D C full cover A).mp hq).1
  exact congrArg inst (fixed_rank only p q ((below_iff only A q).mpr le) (small Q hq)).symm

/-- The optimum holds across all answer relations and arbitrary choices
    of auxiliary variables. A shortest presentation is always maximal. -/
theorem shortest_sound {P} (hit : shortest only letters U is D C = some P) :
    Valid U (emit P) ∧ Answers D C (projects (emit P)) ∧ Maximal U D C (projects (emit P)) ∧
    ∀ (B : Type) (F : Constraint rank (Fin n ⊕ B)), Valid U F → Answers D C (projects F) →
      (emit P).length ≤ F.length := by
  obtain ⟨hp,small⟩ := shortest_spec hit
  obtain ⟨v,ok,eq⟩ := accepted_answers only letters U is D C full cover A hp
  refine ⟨v,ok,eq.symm ▸ shortest_maximal only letters U is D C full cover A hit,?_⟩
  intro B F valid good
  obtain ⟨Q,hq,same⟩ := List.mem_map.mp
    ((solutions only letters U is D C full cover A _).mpr ⟨⟨B,F,valid,rfl⟩,good⟩)
  have q := ((accepted_iff only letters U is D C full cover A).mp hq).1
  exact Nat.le_trans (small Q hq) (minimal_presentation Q only A q
    (fun g => Iff.of_eq (congrFun same.symm g)))

end JCA.Constants

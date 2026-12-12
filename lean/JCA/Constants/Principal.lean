import JCA.Constants.Shortest

namespace JCA.Constants

variable {S I : Type} {rank : S → Nat} {n : Nat}
    [DecidableEq S] (only : ∀ s, rank s = 0) (letters : List S)
    (U : Fin n → Prop) [DecidablePred U] (is : List I)
    (D C : I → Constraint rank (Fin n))

/-- Check one shortest candidate against all accepted tuples. If
    there is a greatest answer, every shortest candidate presents it. -/
def greatest : Option (Constraint rank (Fin n ⊕ Empty)) :=
  let xs := accepted only letters U is D C
  match shortestIn xs with
  | none => none
  | some P => if xs.all (fun Q => included Q P) then some (emit P) else none

variable (full : ∀ s, s ∈ letters) (cover : ∀ i, i ∈ is) (A : Alphabet rank)
include full cover A

theorem principal_test {P} (hit : shortest only letters U is D C = some P) :
    (accepted only letters U is D C).all (fun Q => included Q P) ↔
      Principal U D C (inst P) := by
  have hp := (shortest_spec hit).1
  obtain ⟨p,sol⟩ := (accepted_iff only letters U is D C full cover A).mp hp
  rw [List.all_eq_true]
  constructor
  · intro le
    refine ⟨sol,?_⟩
    intro R good
    obtain ⟨Q,hq,rfl⟩ := List.mem_map.mp ((solutions only letters U is D C full cover A _).mpr good)
    exact (included_iff only A p).mp (le Q hq)
  · intro princ Q hq
    exact (included_iff only A p).mpr
      (princ.2 _ ((accepted_iff only letters U is D C full cover A).mp hq).2)

theorem greatest_sound {E} (yes : greatest only letters U is D C = some E) :
    Valid U E ∧ Principal U D C (projects E) ∧
    ∀ (B : Type) (F : Constraint rank (Fin n ⊕ B)), Valid U F → Answers D C (projects F) →
      E.length ≤ F.length := by
  dsimp only [greatest] at yes
  split at yes
  · contradiction
  · rename_i P hit
    split at yes
    · rename_i h
      cases yes
      obtain ⟨v,_,_,small⟩ := shortest_sound only letters U is D C full cover A hit
      have p := ((accepted_iff only letters U is D C full cover A).mp (shortest_spec hit).1).1
      exact ⟨v,(emit_exact P only p).eq.symm ▸
        (principal_test only letters U is D C full cover A hit).mp h,small⟩
    · contradiction

theorem greatest_iff :
    (greatest only letters U is D C).isSome ↔ ∃ R, Principal U D C R := by
  constructor
  · intro yes
    obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨_,(greatest_sound only letters U is D C full cover A hit).2.1⟩
  · rintro ⟨R,princ⟩
    have yes := (exists_solution ..).mp ⟨R,princ.1⟩
    obtain ⟨P,hit⟩ := Option.isSome_iff_exists.mp
      ((shortest_iff only letters U is D C full cover A).mpr yes)
    have max := shortest_maximal only letters U is D C full cover A hit
    have eq := max.2 R princ.1 (princ.2 _ max.1)
    have good := (principal_test only letters U is D C full cover A hit).mpr (eq ▸ princ)
    unfold shortest at hit
    simp [greatest,hit,good]

end JCA.Constants

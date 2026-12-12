import JCA.Constants.Enumerate
import JCA.Decision.Semi

namespace JCA.Constants
open Pattern

variable {S I : Type} {rank : S → Nat} {n : Nat} [DecidableEq S]
    (only : ∀ s, rank s = 0) (letters : List S)
    (U : Fin n → Prop) [DecidablePred U]
    (is : List I) (D C : I → Constraint rank (Fin n))

def search :=
  (pool only letters U).find? (Decision.verifyRows U is D C)

variable (full : ∀ s, s ∈ letters) (cover : ∀ i, i ∈ is) (A : Alphabet rank)
include full cover A

theorem search_sound {P} (ok : search only letters U is D C = some P) :
    Canonical U P ∧ Answers D C (inst P) :=
  ⟨(mem_pool _ _ _ full _).mp (List.mem_of_find?_eq_some ok),
    ((Decision.verify_rows _ _ _ _ cover A _).mp (List.find?_some ok)).2⟩

theorem search_iff :
    (search only letters U is D C).isSome ↔ HasPrefixAnswer U D C := by
  constructor
  · intro ok
    obtain ⟨P,yes⟩ := Option.isSome_iff_exists.mp ok
    obtain ⟨can,checks⟩ := search_sound only letters U is D C full cover A yes
    exact (prefix_patterns _ A _ _).mpr ⟨_,P,canonical_fresh only can,checks⟩
  · intro yes
    obtain ⟨_,P,fresh,checks⟩ := (prefix_patterns _ A _ _).mp yes
    obtain ⟨Q,can,eq⟩ := normalize only A.base fresh
    rw [← eq] at checks
    have hit := (Decision.verify_rows U _ _ _ cover A _).mpr
      ⟨canonical_fresh only can,checks⟩
    cases result : search only letters U is D C with
    | some => rfl
    | none =>
      exact (List.find?_eq_none.mp result Q ((mem_pool _ _ _ full _).mpr can) hit).elim

theorem search_answers {P} (ok : search only letters U is D C = some P) :
    Valid U (emit P) ∧ Answers D C (projects (emit P)) ∧
      (emit P).length ≤ ((Colouring.indices n).filter fun i => decide (¬U i)).length := by
  obtain ⟨can,checks⟩ := search_sound only letters U is D C full cover A ok
  exact ⟨emit_valid P only A.base can,by rwa [(emit_exact P only can).eq],emit_bound P can⟩

end JCA.Constants

import JCA.Constants.Emit
import JCA.Decision.Enumerate

namespace JCA.Constants
open Pattern Colouring

variable {S : Type} {rank : S → Nat} {n : Nat}
    (only : ∀ s, rank s = 0) (letters : List S)

def origins (i : Fin n) := List.ofFn fun j : Fin (i.val+1) => j.castLE i.isLt

@[simp] theorem origin_mem (i x : Fin n) : x ∈ origins i ↔ x ≤ i := by
  rw [origins,List.mem_ofFn]
  constructor
  · rintro ⟨j,rfl⟩
    exact Nat.le_of_lt_succ j.isLt
  · intro le
    exact ⟨⟨x.val,Nat.lt_succ_of_le le⟩,rfl⟩

variable (U : Fin n → Prop) [DecidablePred U]

def choices (i : Fin n) : List (Pattern rank (Fin n)) :=
  if U i then [.hole i] else
    (origins i).map hole ++ letters.map fun s => lift (atom s (only s))

def rooted (P : Fin n → Pattern rank (Fin n)) :=
  (indices n).all fun i => match P i with
    | .hole x => self x (P x)
    | .node .. => true

theorem rooted_iff (P : Fin n → Pattern rank (Fin n)) :
    rooted P ↔ ∀ i x, P i = .hole x → P x = .hole x := by
  rw [rooted,List.all_eq_true]
  constructor
  · intro yes i x eq
    have h := yes _ (mem_indices i)
    rw [eq] at h
    exact (self_iff ..).mp h
  · intro h i _
    cases eq : P i with
    | node => rfl
    | hole x => exact (self_iff ..).mpr (h i x eq)

/-- Each universal position represents itself. An existential may use
    a constant or any representative up to and including that position.
    The final test excludes references to aliases. -/
def pool :=
  (Decision.tuples n (choices only letters U)).filter rooted

theorem mem_pool (full : ∀ s, s ∈ letters) (P : Fin n → Pattern rank (Fin n)) :
    P ∈ pool only letters U ↔ Canonical U P := by
  rw [pool,List.mem_filter,Decision.mem_tuples,rooted_iff]
  constructor
  · rintro ⟨entries,roots⟩
    constructor
    · intro i hi
      simpa [choices,hi] using entries i
    · intro i x e
      refine ⟨?_,roots i x e⟩
      have ok := entries i
      rw [choices,e] at ok
      split at ok
      · have : x = i := by simpa using ok
        omega
      · rcases List.mem_append.mp ok with h | h
        · simpa using h
        · obtain ⟨s,_,bad⟩ := List.mem_map.mp h
          contradiction
  · intro can
    refine ⟨?_,fun i x e => (can.origin _ _ e).2⟩
    intro i
    rw [choices]
    split
    · exact List.mem_singleton.mpr (can.input _ (by assumption))
    · cases e : P i with
      | hole x =>
        exact List.mem_append_left _ (List.mem_map.mpr
          ⟨x,(origin_mem _ _).mpr (can.origin _ _ e).1,rfl⟩)
      | node s args =>
        exact List.mem_append_right _ (List.mem_map.mpr ⟨s,full s,(leaf_eq only s args).symm⟩)

end JCA.Constants

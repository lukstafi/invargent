import JCA.Maximal.Join
import JCA.Maximal.Prune

namespace JCA.Maximal
open Pattern Certificate

variable {S X Y : Type} {rank : S → Nat} {n : Nat}

theorem idx {x : X} [DecidableEq X] {xs : List X} (mem : x ∈ xs) :
    xs[xs.idxOf x]? = some x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    by_cases h : y = x
    · subst y; simp
    · obtain h'|m := List.mem_cons.mp mem
      · exact (h h'.symm).elim
      · simpa [List.idxOf_cons,show (y == x) = false from beq_eq_false_iff_ne.mpr h] using ih m

def tag [DecidableEq X] (P : Tuple rank n X) (x : X) :=
  (Thesis.Tuples.holes (names n) P).idxOf x

/-- Label a residual by the index of its first occurrence, counting
    occurrences from left to right through the tuple. -/
def normalize [DecidableEq X] (P : Tuple rank n X) : Candidate rank n :=
  fun i => (P i).sub (fun x => hole (tag P x))

theorem normalize_spec [DecidableEq X] (base : Tree rank) (P : Tuple rank n X) :
    inst (normalize P) = inst P := by
  funext g
  apply propext
  constructor
  · rintro ⟨ρ,h⟩
    exact ⟨fun x => ρ (tag P x),fun i => by simpa only [normalize,eval_sub,eval] using h i⟩
  · rintro ⟨θ,h⟩
    let xs := Thesis.Tuples.holes (names n) P
    refine ⟨fun j => (xs[j]?.map θ).getD base,?_⟩
    intro i
    rw [h,normalize,eval_sub]
    apply congr_eval
    intro x occ
    have mem : x ∈ xs := List.mem_flatMap.mpr ⟨i,mem_names i,(mem_vars ..).mpr occ⟩
    rw [eval,show xs[tag P x]? = some x from idx mem]
    rfl

attribute [local instance] Decision.termEq

/-- Combine a nonempty finite list of seeds. Trimming the name type
    back to Nat after every join keeps the algorithm first-order. -/
def combine [DecidableEq S] (first : Candidate rank n) :
    List (Candidate rank n) → Candidate rank n
  | [] => first
  | q :: qs => normalize (join q (combine first qs))

theorem combine_iff [DecidableEq S] (A : Alphabet rank) (R : Tuple rank n Y)
    (first : Candidate rank n) (others : List (Candidate rank n)) :
    Above (inst R) (inst (combine first others)) ↔
      ∀ P ∈ first :: others, Above (inst R) (inst P) := by
  induction others with
  | nil => simp [combine]
  | cons q qs ih =>
    rw [combine,normalize_spec A.base,join_iff A,ih]
    simp only [List.forall_mem_cons]
    exact ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩,fun h => ⟨h.2.1,h.1,h.2.2⟩⟩

end JCA.Maximal

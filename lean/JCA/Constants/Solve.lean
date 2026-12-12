import JCA.Constants.Search

namespace JCA.Constants
open Pattern

variable {S I : Type} {rank : S → Nat} {n : Nat}

theorem unique (only : ∀ s, rank s = 0) (same : ∀ a b : S, a = b)
    (s t : Tree rank) : s = t := by
  cases s with
  | node a xs =>
    cases t with
    | node b ys =>
      obtain rfl := same a b
      congr 1
      funext i
      exact False.elim (by have := only a; have := i.isLt; omega)

theorem trivial_answer (only : ∀ s, rank s = 0) (base : Tree rank) (same : ∀ a b : S, a = b)
    (U : Fin n → Prop) (D C : I → Constraint rank (Fin n)) :
    Valid U ([] : Constraint rank (Fin n ⊕ Empty)) ∧
    Answers D C (projects ([] : Constraint rank (Fin n ⊕ Empty))) := by
  have every (g : Fin n ⊕ Empty → Tree rank) : Holds [] g := by simp [Holds]
  have eq := unique only same
  exact ⟨fun _ => ⟨fun _ _ => base,⟨fun _ _ _ => eq ..,fun _ _ _ _ _ => rfl⟩,fun _ => every _⟩,
    fun _ => ⟨⟨fun _ => base,⟨Empty.elim,every _⟩,fun _ _ => eq ..⟩,fun _ _ _ _ _ => eq ..⟩⟩

variable [DecidableEq S] (only : ∀ s, rank s = 0) (letters : List S)
    (U : Fin n → Prop) [DecidablePred U]
    (is : List I) (D C : I → Constraint rank (Fin n))

def singleton : List S → Bool
  | [] => true
  | a :: as => as.all (· == a)

theorem singleton_iff (full : ∀ s, s ∈ letters) :
    singleton letters ↔ ∀ a b : S, a = b := by
  cases letters with
  | nil => exact ⟨fun _ a => (List.not_mem_nil (full a)).elim,fun _ => rfl⟩
  | cons x xs =>
    rw [singleton,List.all_eq_true]
    constructor
    · intro yes
      have eq (s : S) : s = x := (List.mem_cons.mp (full s)).elim id
        (fun hs => eq_of_beq (yes _ hs))
      exact fun a b => (eq a).trans (eq b).symm
    · exact fun same a _ => beq_iff_eq.mpr (same a x)

theorem many (base : Tree rank) (more : ¬singleton letters) : Nonempty (Alphabet rank) := by
  by_cases same : ∀ a b : S, a = b
  · cases letters with
    | nil => exact (more rfl).elim
    | cons x xs =>
      exact (more (List.all_eq_true.mpr (fun y _ => beq_iff_eq.mpr (same y x)))).elim
  · obtain ⟨a,h⟩ := Classical.not_forall.mp same
    obtain ⟨b,ne⟩ := Classical.not_forall.mp h
    exact ⟨⟨base,a,b,ne⟩⟩

/-- The finite signature is given by a covering list. The procedure
    returns equations over the original coordinates. -/
def solve : Option (Constraint rank (Fin n ⊕ Empty)) :=
  if singleton letters then some [] else (search only letters U is D C).map emit

variable (full : ∀ s, s ∈ letters) (cover : ∀ i, i ∈ is) (base : Tree rank)
include full cover base

theorem solve_sound {E} (ok : solve only letters U is D C = some E) :
    Valid U E ∧ Answers D C (projects E) ∧
    E.length ≤ ((Colouring.indices n).filter fun i => decide (¬U i)).length := by
  unfold solve at ok
  split at ok
  · rename_i h
    cases ok
    obtain ⟨v,a⟩ := trivial_answer only base ((singleton_iff letters full).mp h) U D C
    exact ⟨v,a,Nat.zero_le _⟩
  · rename_i h
    obtain ⟨A⟩ := many letters base h
    obtain ⟨P,yes,rfl⟩ := Option.map_eq_some'.mp ok
    exact search_answers only letters U is D C full cover A yes

theorem solve_iff :
    (solve only letters U is D C).isSome ↔ HasPrefixAnswer U D C := by
  unfold solve
  split
  · rename_i h
    exact ⟨fun _ => ⟨Empty,_,trivial_answer only base ((singleton_iff letters full).mp h) U D C⟩,
      fun _ => rfl⟩
  · rename_i h
    obtain ⟨A⟩ := many letters base h
    rw [Option.isSome_map']
    exact search_iff only letters U is D C full cover A

omit [DecidablePred U] in
theorem solve_plain :
    (solve only letters (fun _ : Fin n => False) is D C).isSome ↔ HasAnswer D C := by
  rw [solve_iff only letters _ _ D C full cover base]
  constructor
  · rintro ⟨B,E,_,ok⟩
    exact ⟨B,E,ok⟩
  · intro yes
    by_cases h : singleton letters
    · exact ⟨Empty,_,trivial_answer only base ((singleton_iff letters full).mp h) _ D C⟩
    · obtain ⟨A⟩ := many letters base h
      exact (plain_iff A D C).mp yes

end JCA.Constants

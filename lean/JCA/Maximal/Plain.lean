import JCA.Maximal.Tail

namespace JCA.Maximal.Plain

variable {S I X : Type} {rank : S → Nat} {n : Nat}

def U (_ : Fin n) := False
instance : DecidablePred (U (n := n)) := fun _ => isFalse id

/-- Ordinary JCA tests the projected relation with no prefix game. -/
def IsMax (D C : I → Constraint rank (Fin n)) (E : Constraint rank (Fin n ⊕ X)) :=
  Answers D C (projects E) ∧ ∀ (B : Type) (F : Constraint rank (Fin n ⊕ B)),
    Answers D C (projects F) → Above (projects F) (projects E) → Above (projects E) (projects F)

variable {D C : I → Constraint rank (Fin n)} {E : Constraint rank (Fin n ⊕ X)}

theorem tail {R : Public rank n} {g} (h : R g) : TailValid U R :=
  ⟨fun _ => g,⟨fun _ _ b => b.elim,
    fun _ _ _ _ _ => rfl⟩,fun _ => h⟩

theorem top (base : Tree rank) (g : Fin n → Tree rank) :
    projects ([] : Presentation rank n) g := ⟨fun _ => base,by simp [Holds]⟩

theorem maximal_iff (A : Alphabet rank) :
    IsMax D C E ↔ Maximal.IsMax U D C (projects E) := by
  rw [tail_max_iff A]
  constructor
  · rintro ⟨ans,max⟩
    refine ⟨?_,ans,fun _ _ _ => max _ _⟩
    by_cases sat : ∃ g, projects E g
    · obtain ⟨_,h⟩ := sat
      exact tail h
    · have no (i : I) : False := by
        obtain ⟨_,h,_⟩ := (ans i).1
        exact sat ⟨_,h⟩
      have larger := max Nat [] (fun i => (no i).elim) (fun g _ => top A.base g)
      exact tail (larger _ (top A.base (fun _ => A.base)))
  · rintro ⟨⟨_,_,win⟩,ans,max⟩
    refine ⟨ans,?_⟩
    intro B F ok above
    exact max B F (tail (above _ (win (fun _ => A.base)))) ok above

variable (D C) (base : Tree rank)

include base in
theorem empty (no : ∀ _ : I, False) :
    Solutions U D C (projects E) (rank := rank) [[]] := by
  have valid : Valid U ([] : Presentation rank n) :=
    fun _ => ⟨fun _ _ => base,⟨fun _ _ h => h.elim,fun _ _ _ _ _ => rfl⟩,
      fun _ => by simp [Holds]⟩
  constructor
  · constructor
    · intro p m
      cases List.mem_singleton.mp m
      exact ⟨⟨⟨Nat,[],rfl,valid⟩,fun i => (no i).elim⟩,fun g _ => top base g⟩
    · exact fun _ _ _ => ⟨_,.head _,fun g _ => top base g⟩
    · simp
  · intro p m; cases List.mem_singleton.mp m; exact valid

variable [DecidableEq S] [DecidableEq X] (rows : List I) (E)

/-- With no implications even an inconsistent seed is an ordinary JCA
    answer. Its unique maximal extension is the empty conjunction. -/
def maximize : Option (List (Presentation rank n)) :=
  if rows.isEmpty then some [[]] else Maximal.maximize U rows D C base E

theorem spec (A : Alphabet rank) (all : ∀ i, i ∈ rows) {result}
    (h : maximize D C E base rows = some result) :
    Solutions U D C (projects E) result := by
  unfold maximize at h
  split at h
  · rename_i vacuous
    cases h
    apply empty D C base
    intro i
    have m := all i
    rw [List.isEmpty_iff.mp vacuous] at m
    contradiction
  · exact maximize_spec U rows D C base E A all h

theorem success (A : Alphabet rank) (all : ∀ i, i ∈ rows)
    (ans : Answers D C (projects E)) :
    ∃ result, maximize D C E base rows = some result ∧ result ≠ [] ∧
      Solutions U D C (projects E) result := by
  cases rows with
  | nil => exact ⟨[[]],rfl,by simp,empty D C base (fun i => by have := all i; contradiction)⟩
  | cons i rows =>
    obtain ⟨_,h,_⟩ := (ans i).1
    exact tail_success (i :: rows) base A all (tail h) ans

theorem all_maxima (A : Alphabet rank) (all : ∀ i, i ∈ rows) {result}
    (h : maximize D C E base rows = some result) {B : Type} (F : Constraint rank (Fin n ⊕ B)) :
    (∃ T ∈ result, projects T = projects F) ↔
      IsMax D C F ∧ Above (projects F) (projects E) := by
  rw [maximal_iff A]
  exact (spec D C E base rows A all h).exact_list _

end JCA.Maximal.Plain

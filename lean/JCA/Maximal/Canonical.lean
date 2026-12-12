import JCA.Maximal.Uniform

namespace JCA.Maximal.Uniform
open Pattern Certificate

variable {S H I : Type} {rank : S → Nat} {n : Nat}
  {U : Fin n → Prop} {D C : I → Constraint rank (Fin n)}
  [DecidableEq S] [DecidableEq H] (P : Tuple rank n H)

attribute [local instance] Decision.termEq

/-- Use a public coordinate for every residual that has one, including
    coordinates in existential positions. Leave all others private. -/
def link (p : H) : Pattern rank (Fin n ⊕ H) :=
  match (names n).find? fun i => decide (P i = hole p) with
  | some i => hole (.inl i)
  | none => hole (.inr p)

def emit := equations (names n) (fun i => (P i).sub (link P))

theorem holds {g : Fin n → Tree rank} {b θ : H → Tree rank}
    (eq : ∀ i, g i = (P i).eval θ) (fixed : ∀ p, Hidden P p → θ p = b p) :
    Holds (emit P) (Sum.elim g b) := by
  rw [emit,holds_equations (fun i => mem_names i)]
  intro i
  rw [eq,eval_sub]
  apply congr_eval
  intro p occ
  unfold link
  split
  · rename_i j hit
    have d := List.find?_some hit
    have hj : P j = hole p := of_decide_eq_true d
    rw [eval,Sum.elim_inl,eq j,hj,eval]
  · rename_i miss
    apply fixed
    refine ⟨⟨i,occ⟩,?_⟩
    rintro ⟨j,hj⟩
    exact List.find?_eq_none.mp miss j (mem_names j) (decide_eq_true hj)

theorem projects_emit : projects (emit P) = inst P := by
  funext g
  apply propext
  constructor
  · rintro ⟨b,h⟩
    rw [emit,holds_equations (fun i => mem_names i)] at h
    exact ⟨fun p => (link P p).eval (Sum.elim g b),
      fun i => (h i).trans (eval_sub ..)⟩
  · rintro ⟨θ,h⟩
    exact ⟨θ,holds P h (fun _ _ => rfl)⟩

theorem valid_emit (f : Fresh U P) : Valid U (emit P) := by
  intro b
  refine ⟨_,legal_assign U P f b,?_⟩
  intro t
  apply holds P (θ := assign U P b t) (fun _ => rfl)
  intro p hidden
  have no : ¬ ∃ i, U i ∧ P i = hole p := fun ⟨i,_,eq⟩ => hidden.2 ⟨i,eq⟩
  simp [assign,no]

theorem sufficient (A : Alphabet rank) (ok : Admissible U D C (inst P)) (extra : Compatible P D) :
    Success U D C (emit P) := by
  refine ⟨valid_emit P ((admissible_iff A P).mp ok).1,?_,?_⟩
  · rw [projects_emit]; exact ok.2
  · intro i b
    obtain ⟨θ,fixed,h⟩ := extra i b
    exact ⟨_,holds P (fun _ => rfl) fixed,h⟩

theorem canonical (A : Alphabet rank) :
    Accepted U D C (inst P) ↔ Success U D C (emit P) := by
  constructor
  · exact fun ok => sufficient P A (ordinary ok) (necessary A ok)
  · exact fun ok => ⟨_,_,projects_emit P,ok⟩

omit [DecidableEq S] [DecidableEq H] in
theorem criterion (A : Alphabet rank) :
    Accepted U D C (inst P) ↔ Admissible U D C (inst P) ∧ Compatible P D := by
  classical
  exact ⟨fun ok => ⟨ordinary ok,necessary A ok⟩,fun h => (canonical P A).mpr
    (sufficient P A h.1 h.2)⟩

end JCA.Maximal.Uniform

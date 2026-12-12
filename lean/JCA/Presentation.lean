import JCA.Answers

namespace JCA
open Pattern

variable {S H B I : Type} {rank : S → Nat} {n : Nat}
    (U : Fin n → Prop) (P : Fin n → Pattern rank H)

/-- Validity keeps all extra variables universally quantified outside Q.
    The play may depend on them. -/
def Valid (E : Constraint rank (Fin n ⊕ B)) :=
  ∀ b : B → Tree rank, ∃ play, Legal U play ∧ ∀ x, Holds E (Sum.elim (play x) b)

def Presentable :=
  ∃ (B : Type) (E : Constraint rank (Fin n ⊕ B)), Presents E P ∧ Valid U E

theorem presented_wins (base : Tree rank) (h : Presentable U P) : Wins U P := by
  obtain ⟨B,E,pres,ok⟩ := h
  obtain ⟨play,legal,win⟩ := ok (fun _ => base)
  exact ⟨play,legal,fun x => (pres _).mp ⟨_,win x⟩⟩

/-- Occurrences of universal parameters refer directly to their input
    coordinate. Extra coordinates for those parameters become unused. -/
noncomputable def expose (p : H) : Pattern rank (Fin n ⊕ H) := by
  classical
  exact if h : ∃ i, U i ∧ P i = .hole p then .hole (.inl h.choose) else .hole (.inr p)

noncomputable def presentation :=
  equations (List.ofFn (fun i : Fin n => i)) (fun i => (P i).sub (expose U P))

theorem holds_presentation (g : Fin n → Tree rank) (ρ : H → Tree rank) :
    Holds (presentation U P) (Sum.elim g ρ) ↔
      ∀ i, g i = (P i).eval (assign U P ρ g) := by
  rw [presentation, holds_equations (xs := List.ofFn (fun i : Fin n => i)) (fun i => List.mem_ofFn.mpr ⟨i,rfl⟩)]
  have same : (fun p => eval (Sum.elim g ρ) (expose U P p)) = assign U P ρ g := by
    funext p
    unfold expose assign
    split <;> rfl
  simp only [eval_sub, same]

theorem presentation_exact : Presents (presentation U P) P := by
  intro g
  simp only [projects,holds_presentation,inst]
  constructor
  · rintro ⟨ρ,eq⟩; exact ⟨_,eq⟩
  · rintro ⟨ρ,eq⟩
    have keep : assign U P ρ g = ρ := by
      funext p
      unfold assign
      split
      · rename_i h
        rw [eq, h.choose_spec.2, eval]
      · rfl
    exact ⟨ρ,by rwa [keep]⟩

theorem presentation_valid (fresh : Fresh U P) : Valid U (presentation U P) := by
  intro ρ
  let play := fun x i => eval (assign U P ρ x) (P i)
  have legal := legal_assign U P fresh ρ
  refine ⟨play,legal,?_⟩
  intro x
  have same : assign U P ρ (play x) = assign U P ρ x := by
    funext p
    unfold assign
    split
    · rename_i h
      exact legal.1 x _ h.choose_spec.1
    · rfl
  rw [holds_presentation,same]
  exact fun _ => rfl

/-- FSCD lem:prefix, including the syntactic presentation in (1). -/
theorem presentation_criterion (A : Alphabet rank) :
    (Presentable U P ↔ Wins U P) ∧ (Wins U P ↔ Fresh U P) := by
  have test := prefix_criterion U P A.base A.first A.second A.diff
  exact ⟨⟨presented_wins U P A.base, fun win =>
    ⟨_,_,presentation_exact U P, presentation_valid U P (test.mp win)⟩⟩,test⟩

def HasPrefixAnswer (D C : I → Constraint rank (Fin n)) :=
  ∃ (B : Type) (E : Constraint rank (Fin n ⊕ B)), Valid U E ∧ Answers D C (projects E)

theorem prefix_patterns (A : Alphabet rank) (D C : I → Constraint rank (Fin n)) :
    HasPrefixAnswer U D C ↔
      ∃ (H : Type) (P : Fin n → Pattern rank H), Fresh U P ∧ Answers D C (inst P) := by
  constructor
  · rintro ⟨B,E,valid,h⟩
    obtain ⟨play,_,sat⟩ := valid (fun _ => A.base)
    have solution : projects E (play (fun _ => A.base)) := ⟨_,sat _⟩
    obtain ⟨P,pres⟩ := presents_of_sat solution
    have test := presentation_criterion U P A
    rw [pres.eq] at h
    exact ⟨_,P,test.2.mp (test.1.mp ⟨_,_,pres,valid⟩),h⟩
  · rintro ⟨H,P,fresh,h⟩
    refine ⟨_,_,presentation_valid U P fresh,?_⟩
    rwa [(presentation_exact U P).eq]

end JCA

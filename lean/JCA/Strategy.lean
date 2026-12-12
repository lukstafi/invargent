import JCA.Presentation

namespace JCA
open Pattern

variable {S H : Type} {rank : S → Nat} {n : Nat} (U : Fin n → Prop)

/-- Terms use the original coordinate names. Inputs are copied. At an
    existential position only earlier inputs can occur, so every datum
    before the first input has a ground term. -/
def Strategy (B : Fin n → Pattern rank (Fin n)) :=
  (∀ i, U i → B i = .hole i) ∧
  ∀ j, ¬ U j → ∀ i, occurs i (B j) → U i ∧ i < j

theorem Strategy.fresh {U : Fin n → Prop} {B : Fin n → Pattern rank (Fin n)}
    (s : Strategy U B) : Fresh U B := by
  intro i hi
  refine ⟨i,s.1 i hi,?_⟩
  intro j lt occ
  by_cases hj : U j
  · rw [s.1 j hj] at occ
    have : i = j := occ
    omega
  · have := (s.2 _ hj i occ).2
    omega

variable (P : Fin n → Pattern rank H) (ρ : H → Tree rank)

/-- Freeze just the nuisance parameters. Input parameters become
    references to their unique source coordinate. -/
noncomputable def freeze (p : H) : Pattern rank (Fin n) := by
  classical
  exact if h : ∃ i, U i ∧ P i = .hole p then .hole h.choose else lift (ρ p)

noncomputable def strategyAt (j : Fin n) := (P j).sub (freeze U P ρ)

theorem strategy_eval (x : Fin n → Tree rank) (j : Fin n) :
    (strategyAt U P ρ j).eval x = eval (assign U P ρ x) (P j) := by
  rw [strategyAt, eval_sub]
  congr 1
  funext p
  unfold freeze assign
  split
  · rfl
  · exact eval_lift _ _

theorem strategy_scope (fresh : Fresh U P) : Strategy U (strategyAt U P ρ) := by
  constructor
  · intro i hi
    obtain ⟨p,eq,early⟩ := fresh _ hi
    have h : ∃ j, U j ∧ P j = .hole p := ⟨i,hi,eq⟩
    obtain ⟨hj,ej⟩ := h.choose_spec
    have same : h.choose = i := by
      rcases (show h.choose < i ∨ h.choose = i ∨ i < h.choose by omega) with lt | r | gt
      · exact (early _ lt (by rw [ej]; exact rfl)).elim
      · exact r
      · obtain ⟨q,e,avoid⟩ := fresh _ hj
        exact (avoid i gt (by rw [eq, Pattern.hole.inj (e.symm.trans ej)]; exact rfl)).elim
    simp only [strategyAt,eq,sub,freeze,dif_pos h,same]
  · intro j hj i occ
    obtain ⟨p,hp,here⟩ := (occurs_sub (P j) (freeze U P ρ) i).mp occ
    unfold freeze at here
    split at here
    · rename_i h
      obtain ⟨hi,eq⟩ := h.choose_spec
      cases (show h.choose = i from Eq.symm here)
      refine ⟨hi,?_⟩
      apply Nat.lt_of_not_ge
      intro le
      have lt : j < h.choose := by
        have ne : j ≠ h.choose := fun e => hj (e.symm ▸ hi)
        omega
      obtain ⟨q,e,avoid⟩ := fresh _ hi
      exact avoid _ lt (by rw [Pattern.hole.inj (e.symm.trans eq)]; exact hp)
    · exact (no_lift _ _ here).elim

theorem strategy_keeps {g : Fin n → Tree rank} (w : ∀ i, g i = (P i).eval ρ) :
    inst (strategyAt U P ρ) g := by
  refine ⟨g,?_⟩
  have same : assign U P ρ g = ρ := by
    funext p
    unfold assign
    split
    · rename_i h
      rw [w,h.choose_spec.2,eval]
    · rfl
  intro i
  rw [strategy_eval, same, w i]

theorem strategy_subset {g : Fin n → Tree rank} (h : inst (strategyAt U P ρ) g) :
    inst P g := by
  obtain ⟨x,e⟩ := h
  exact ⟨assign U P ρ x,fun i => (e i).trans (strategy_eval U P ρ x i)⟩

/-- FSCD lem:strategy. The forward implication specializes at the
    consistency witness of the single implication. -/
theorem term_strategy (A : Alphabet rank) (D C : Constraint rank (Fin n)) :
    HasPrefixAnswer U (fun _ : Unit => D) (fun _ => C) ↔
      ∃ B, Strategy U B ∧ Checks D C B := by
  rw [prefix_patterns U A]
  constructor
  · rintro ⟨H,P,fresh,answers⟩
    obtain ⟨⟨g,⟨ρ,e⟩,ok⟩,rel⟩ := answers ()
    refine ⟨_,strategy_scope U P ρ fresh,(checks_iff A D C _).mpr
      ⟨⟨g,strategy_keeps U P ρ e,ok⟩,?_⟩⟩
    exact fun t h => rel t (strategy_subset U P ρ h)
  · rintro ⟨B,scope,check⟩
    exact ⟨_,B,scope.fresh,fun _ => (checks_iff A D C B).mp check⟩

end JCA

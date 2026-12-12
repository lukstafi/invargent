import JCA.Designated.Synthesis

namespace JCA.Designated
open Pattern

abbrev Mask (n : Nat) := Fin n → Prop
abbrev Var (n : Nat) (B : Type) := Fin n ⊕ B
abbrev Matrix {S : Type} (rank : S → Nat) (n : Nat) (B : Type) :=
  Constraint rank (Var n B)
abbrev Read (n : Nat) (B : Type) := Fin n → Var n B → Prop

variable {S B : Type} {rank : S → Nat} {n : Nat}
    (U T : Mask n)

def retained (i : Fin n) := U i ∧ ¬ T i

/-- Leading fresh inputs come before all public moves. Even an original
    move to be replaced in the matrix is played, since other witnesses
    may refer to its unmodified value. -/
def leading : Information (Var n B) where
  source := Sum.elim U (fun _ => True)
  sees
    | _, .inr _ => True
    | .inl i, .inl j => j < i
    | .inr _, .inl _ => False

/-- Move T and B to a final existential block. -/
def trailing : Information (Var n B) where
  source := Sum.elim (retained U T) (fun _ => False)
  sees
    | .inr _, _ => True
    | .inl i, .inl j => T i ∨ j < i
    | .inl _, .inr _ => False

def kept : Information (Fin n) where
  source := retained U T
  sees i j := T i ∨ j < i

variable (E : Matrix rank n B)

theorem leading_iff : (leading U).Wins E ↔ Valid U E := by
  constructor
  · rintro ⟨G,legal,wins⟩ b
    let play := fun t i => G (Sum.elim t b) (.inl i)
    refine ⟨play,⟨?_,?_⟩,?_⟩
    · exact fun t i hi => legal.1 (.inl i) hi _
    · intro t v i hi same
      apply legal.2 (.inl i) hi
      rintro (j|x) u s
      · exact same _ u s
      · rfl
    · intro t
      have eq : Sum.elim (play t) b = G (Sum.elim t b) := by
        funext s
        cases s with
        | inl => rfl
        | inr x => exact (legal.1 (.inr x) trivial (Sum.elim t b)).symm
      rw [eq]; exact wins _
  · intro valid
    let play := fun b => (valid b).choose
    let privatePart := fun (t : Var n B → Tree rank) (b : B) => t (Sum.inr b : Var n B)
    let pub := fun (t : Var n B → Tree rank) (i : Fin n) => t (Sum.inl i : Var n B)
    let G := fun t => Sum.elim (play (privatePart t) (pub t)) (privatePart t)
    refine ⟨G,⟨?_,?_⟩,?_⟩
    · rintro (i|x) hi t
      · exact (valid _).choose_spec.1.1 _ _ hi
      · rfl
    · rintro (i|x) hi t v same
      · have eq : privatePart t = privatePart v := funext fun x =>
          same (.inr x) trivial trivial
        change play (privatePart t) (pub t) i = play (privatePart v) (pub v) i
        rw [eq]
        exact (valid _).choose_spec.1.2 _ _ _ hi (fun j u s => same (.inl j) u s)
      · exact (hi trivial).elim
    · exact fun t => (valid _).choose_spec.2 _

def Trailing := (trailing U T).Wins E

theorem trailing_iff (base : Tree rank) : Trailing U T E ↔
    ∃ play, (kept U T).Legal play ∧ ∀ t, projects E (play t) := by
  constructor
  · rintro ⟨G,legal,wins⟩
    let extend := fun (t : Fin n → Tree rank) => Sum.elim t (fun _ : B => base)
    let play := fun t i => G (extend t) (.inl i)
    refine ⟨play,⟨?_,?_⟩,?_⟩
    · exact fun i hi t => legal.1 (.inl i) hi _
    · intro i hi t u same
      apply legal.2 (.inl i) hi
      rintro (j|b) s h
      · exact same j s h
      · exact False.elim s
    · intro t
      refine ⟨fun b => G (extend t) (.inr b),?_⟩
      have eq : Sum.elim (play t) (fun b => G (extend t) (.inr b)) = G (extend t) := by
        funext x; cases x <;> rfl
      rw [eq]; exact wins _
  · rintro ⟨play,legal,wins⟩
    let pub := fun (t : Var n B → Tree rank) (i : Fin n) => t (Sum.inl i : Var n B)
    let G := fun t => Sum.elim (play (pub t)) (wins (pub t)).choose
    refine ⟨G,⟨?_,?_⟩,fun t => (wins (pub t)).choose_spec⟩
    · rintro (i|x) hi t
      · exact legal.1 i hi _
      · exact False.elim hi
    · rintro (i|x) hi t v same
      · exact legal.2 _ hi _ _ (fun j s h => same (.inl j) s h)
      · have eq : play (pub t) = play (pub v) := by
          funext j
          by_cases s : retained U T j
          · exact (legal.1 j s _).trans
              ((same (.inl j) s trivial).trans (legal.1 j s (pub v)).symm)
          · exact legal.2 j s _ _ (fun k sk _ => same (.inl k) sk trivial)
        let witness := fun g (h : projects E g) => h.choose
        have congr (g g') (h : projects E g) (h' : projects E g') (same : g = g') :
            witness g h = witness g' h' := by cases same; rfl
        exact congrFun (congr _ _ (wins _) (wins _) eq) x

end JCA.Designated

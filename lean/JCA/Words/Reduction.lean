import JCA.Words.Support
import JCA.Words.Normalize

namespace JCA.Words

variable {S A X : Type} {rank : S → Nat}

def compile (es : System A X) := Gate.batch (Normalize.emit 0 es)

/-- FSCD thm:monadic, word equations to JCA. Only the presence of a
    constant and a unary symbol is required of the monadic signature. -/
theorem reduction (s : Signature rank) (mono : ∀ a, rank a ≤ 1)
    (es : System (Letter rank) X) :
    HasAnswer ((compile es).D s) ((compile es).C s) ↔ Solvable es :=
  ((compile es).reduction s mono).trans
    ((Gate.feasible_iff _).trans (Normalize.normalize es))

/-- When there are no unary symbols the word alphabet is empty. Every unknown can be assigned the empty word. -/
theorem empty_solvable (empty : ∀ _ : A, False) (es : System A X) : Solvable es := by
  have all (e : Expr A X) : eval (fun _ => []) e = [] := by
    induction e with
    | nil => rfl
    | cons a e ih =>
      cases a with
      | inl c => exact (empty c).elim
      | inr x => exact ih
  exact ⟨fun _ => [],fun _ _ => (all _).trans (all _).symm⟩

theorem empty_reduction (empty : ∀ _ : Letter rank, False) (es : System (Letter rank) X) :
    HasAnswer (rank := rank) (X := Empty) (fun _ : Unit => []) (fun _ => []) ↔ Solvable es :=
  ⟨fun _ => empty_solvable empty es,fun _ => ⟨Empty,[],fun _ =>
    ⟨⟨Empty.elim,⟨Empty.elim,by simp [Holds]⟩,by simp [Holds]⟩,by simp [Holds]⟩⟩⟩

end JCA.Words

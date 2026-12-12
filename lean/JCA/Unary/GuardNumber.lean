import JCA.Unary.Guarded
import JCA.Words.Number

namespace JCA.Unary.Guarded
variable {A X B U : Type}

theorem pool_size (a : U) (cs : Words.ThreeSAT.Formula X) :
    (Words.pool (Words.ThreeSAT.encode a cs)).length = 10 * cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [Words.pool,Words.ThreeSAT.encode,List.flatMap_cons,List.flatMap_append,
      List.filterMap_append,List.length_append,List.length_cons] at ih ⊢
    rw [ih,Nat.mul_succ,Nat.add_comm]
    rfl

variable [Subsingleton A] [DecidableEq X] [DecidableEq B]
variable (a : U) (cs : Words.CNF B) (gs : GuardList A X B) (es : System A X)

theorem numbered_iff : Words.Solvable (Words.number (reduce a cs gs es)) ↔
    ∃ σ v, Words.Guarded σ v cs gs es :=
  (Words.number_iff _).trans (reduce_iff a cs gs es)

theorem numbered_size :
    (Words.pool (reduce a cs gs es)).length = 10 * cost cs gs es ∧
    (Words.number (reduce a cs gs es)).length = 4 * cost cs gs es ∧
    Words.Normalize.symbols (Words.number (reduce a cs gs es)) = 14 * cost cs gs es := by
  obtain ⟨m,n⟩ := Words.number_count (reduce a cs gs es)
  rw [m,n]
  exact ⟨(pool_size _ _).trans (congrArg (10 * ·) (compile_size cs gs es)),reduce_size ..⟩

/-- Pull the solution of a numbered output system back to the original
    word and Boolean unknowns. -/
def readWords (τ : Fin (Words.pool (reduce a cs gs es)).length → List U) :=
  extract cs gs es (Words.ThreeSAT.assignment (Words.Number.names _ τ))

theorem readWords_ok {τ} (h : Words.Satisfies τ (Words.number (reduce a cs gs es))) :
    Words.Guarded (readWords a cs gs es τ).1 (readWords a cs gs es τ).2 cs gs es := by
  have restored : Words.Satisfies (Words.Number.names _ τ) (reduce a cs gs es) := by
    intro e m
    rw [← Words.Number.read,← Words.Number.read]
    exact h _ (List.mem_map_of_mem m)
  exact extract_solves cs gs es (Words.ThreeSAT.backward restored)

end JCA.Unary.Guarded

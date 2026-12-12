import JCA.Repeated.Online

namespace JCA.Repeated
open Branching Binary LinearExamples Certificate

variable {S X : Type} [DecidableEq S] {r : S → Nat} {P : Padding r}
  (alphabet : Cover S)

namespace Single
variable (G : Single X P)

def search (x : X) :=
  stage alphabet.items (U 6 G.p) [G.premise] [G.equation (G.word x)] [sample 6 G.inputs]

def independent (x : X) :=
  solve alphabet.items (U 6 G.p) [G.premise] [G.equation (G.word x)] [splitSample 6 G.inputs]

/-- Both solvers receive the same two singleton equation lists.
    The bounded solver receives the tuple with its shared blank split. -/
theorem outcomes {len : X → Nat} {accepts : X → Prop} (ok : G.Correct len accepts) (x : X) :
    ((∃ k, (G.search alphabet x k).isSome = true) ↔ accepts x) ∧
    (G.independent alphabet x).isSome = true := by
  have linear : Independent (names (6+G.p+2)) [splitSample 6 G.inputs] := by
    intro e mem
    obtain rfl := List.mem_singleton.mp mem
    exact split_linear _ _
  have ans := ok.2.2.2.2 x
  exact ⟨(semi_iff _ _ _ _ _ alphabet.complete P.alphabet).trans ans.1,
    (solve_iff _ _ _ _ _ alphabet.complete P.alphabet linear).mpr ans.2⟩

end Single

namespace TapeMachine
variable (P : Padding r)

def Query.success (q : Query r) :=
  ∃ k, (stage alphabet.items (U 6 q.p) [q.premise] [q.conclusion] [Repeated.sample 6 q.inputs] k).isSome = true

theorem success_iff (p : Turing.Diagonal.Program) :
    (query P p).success alphabet ↔ p.Self :=
  (semi_iff _ _ _ _ _ alphabet.complete P.alphabet).trans (query_iff P p)

/-- Exclude a negative recognizer even for this particular stage
    algorithm on the equation pairs produced from program codes. -/
theorem no_failure_test :
    ¬ ∃ t : Turing.Diagonal.Program, t.Language
      (fun w => ¬ Turing.Diagonal.question (query P) (Query.success alphabet) w) :=
  Turing.Diagonal.negative _ _ (success_iff alphabet P)

end TapeMachine
end JCA.Repeated

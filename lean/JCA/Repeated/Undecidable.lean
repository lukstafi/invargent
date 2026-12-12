import JCA.Repeated.Veanes
import JCA.Repeated.One
import JCA.Turing.Language

/- Use the actual Turing decider predicate on program descriptions.
   The target inputs contain just equations, samples and public names. -/
namespace JCA.Repeated.TapeMachine
open LinearExamples Branching Binary
open JCA.Turing.Diagonal (Decider Program.Self)

variable {S : Type} {r : S → Nat} (P : Padding r)

structure Query {S : Type} (r : S → Nat) where
  p : Nat
  premise : Eqn r (Names 6 p)
  conclusion : Eqn r (Names 6 p)
  inputs : Fin p → Tree r

def Query.Yes (q : Query r) := Prefix (U 6 q.p) [q.premise] [q.conclusion] [sample 6 q.inputs]

def Query.Split (q : Query r) :=
  Prefix (U 6 q.p) [q.premise] [q.conclusion] [splitSample 6 q.inputs]

def query (p : Turing.Diagonal.Program) : Query r :=
  let F := quantified p.machine p.statesCover p.alphabet P
  ⟨F.width,merge P F.family.premise,first P (F.family.conclusion (p.word p.encode)),F.family.inputs⟩

theorem query_iff (p : Turing.Diagonal.Program) : (query P p).Yes ↔ p.Self := by
  let F := quantified p.machine p.statesCover p.alphabet P
  let w := p.word p.encode
  have ok := quantified_iff p.machine p.statesCover p.alphabet P w
  change Prefix (U 6 F.width) [merge P F.family.premise] [first P (F.family.conclusion w)]
    [F.family.exampleTree] ↔ _
  rw [first_eq P _ ok.2.1.2.1,prefix_merge]
  exact ok.1

theorem automatic (p : Turing.Diagonal.Program) : (query P p).Split := by
  let F := quantified p.machine p.statesCover p.alphabet P
  let w := p.word p.encode
  have ok := quantified_iff p.machine p.statesCover p.alphabet P w
  change Prefix (U 6 F.width) [merge P F.family.premise] [first P (F.family.conclusion w)]
    [splitSample 6 F.family.inputs]
  rw [first_eq P _ ok.2.1.2.1,prefix_merge]
  exact ok.2.2.1

/-- The decider receives the source word. Even on valid encodings it
    cannot decide the repeated-blank query obtained from that word. -/
theorem no_decider : ¬ ∃ d : Decider, d.Decides (query P) Query.Yes :=
  Turing.Diagonal.no_decider _ _ (query_iff P)

theorem undecidable :
    ¬ ∃ d : Decider, d.Solves (Turing.Diagonal.question (query P) Query.Yes) :=
  Turing.Diagonal.undecidable _ _ (query_iff P)

theorem no_rejection :
    ¬ ∃ t : Turing.Diagonal.Program, t.Language
      (fun w => ¬ Turing.Diagonal.question (query P) Query.Yes w) :=
  Turing.Diagonal.negative _ _ (query_iff P)

end JCA.Repeated.TapeMachine

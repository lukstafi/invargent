import JCA.Repeated.Controls
import JCA.Repeated.Linear
import JCA.LinearExamples.Solve

namespace JCA.Repeated.Universal
open LinearExamples Branching Binary Certificate

variable {S : Type} {r : S → Nat} (P : Padding r)

include P in
/-- A single family realizes all CM2 instances. The lower bound on
    repeated examples and the automatic success on independent examples
    refer to the same ordinary implication at every input. -/
theorem boundary :
    ∃ F : Indexed Instance r, F.Correct accepts ∧ Linear F ∧
      Lower F.family.Asked ∧ Lower F.family.Top ∧ Lower F.family.Two ∧
      Independent (names (6+F.width+2)) [splitSample 6 F.family.inputs] := by
  let F := Indexed.build Interpreter.E.diagram
    (Stacks.glyphs Interpreter.controls Interpreter.symbols)
    (Stacks.letters Interpreter.controls Interpreter.symbols)
    (Stacks.states Interpreter.controls Interpreter.symbols) P start
  have ok : F.Correct accepts := reduction P
  refine ⟨F,ok,linear P,diagonal (fun x => (ok x).1),diagonal (fun x => (ok x).2.2.2.1),
    diagonal (fun x => (ok x).2.2.2.2),?_⟩
  intro e mem
  obtain rfl := List.mem_singleton.mp mem
  exact split_linear _ _

variable [DecidableEq S] (letters : Cover S)

include P in
/-- The general search emits a certificate exactly for positive inputs.
    After splitting the repeated blank, the bounded solver succeeds on
    every input, including the ones that did not terminate. -/
theorem solvers :
    ∃ F : Indexed Instance r, F.Correct accepts ∧ Linear F ∧ Lower F.family.Asked ∧
      ∀ x : Instance,
        ((∃ k, (F.family.search letters.items x k).isSome = true) ↔ accepts x) ∧
        (solve letters.items (Repeated.U 6 F.width) F.family.premise (F.family.conclusion x)
          [splitSample 6 F.family.inputs]).isSome = true := by
  obtain ⟨F,ok,bound,hard,_,_,split⟩ := boundary P
  refine ⟨F,ok,bound,hard,?_⟩
  intro x
  exact ⟨(F.family.search_iff letters.items letters.complete P.alphabet x).trans (ok x).1,
    (solve_iff _ _ _ _ _ letters.complete P.alphabet split).mpr (ok x).2.2.1⟩

end JCA.Repeated.Universal

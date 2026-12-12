import JCA.Repeated.Uniform

namespace JCA.Repeated.Universal
open Stacks Branching LinearExamples Binary

theorem positive : ∃ x, accepts x :=
  ⟨([],⟨0,0,0⟩),_,.same _,rfl⟩

variable {S : Type} {r : S → Nat} (P : Padding r)

/-- The finite system of rigid equations now uses the same hypotheses
    and the same two variables for all CM2 programs. -/
theorem rigid (x : Instance) :
    (∃ d, (Rigid.system Interpreter.E.diagram
      (glyphs Interpreter.controls Interpreter.symbols)
      (letters Interpreter.controls Interpreter.symbols)
      (states Interpreter.controls Interpreter.symbols) .last .last (start x)).Solves d) ↔
        accepts x :=
  (Rigid.reduction _ _ _ _ _ _ _).trans (Interpreter.fixed_shift x.1 x.2)

/-- Two ordinary implications. The public variables, both premises
    and the entire second conclusion are fixed. -/
theorem ordinary :
    (Pair.build Interpreter.E.diagram
      (glyphs Interpreter.controls Interpreter.symbols)
      (letters Interpreter.controls Interpreter.symbols)
      (states Interpreter.controls Interpreter.symbols)
      .last .last P start).Correct accepts :=
  Pair.correct _ _ _ _ _ _ _ _ _ (fun x => Interpreter.fixed_shift x.1 x.2)

include P in
theorem fixed_plain :
    ∃ F : Pair Instance r, F.Correct accepts ∧
      ∃ a : F.V → Pattern r F.V, ∀ M v,
        Plain F.d (F.q (M,v)) [a] ↔ CM2.Terminates M v := by
  let F := Pair.build Interpreter.E.diagram
    (glyphs Interpreter.controls Interpreter.symbols)
    (letters Interpreter.controls Interpreter.symbols)
    (states Interpreter.controls Interpreter.symbols)
    .last .last P start
  obtain ⟨a,mgu⟩ := F.sample_exists (ordinary P) positive
  exact ⟨F,ordinary P,a,fun M v => F.plain_iff (ordinary P) mgu (M,v)⟩

theorem computed [DecidableEq S] (M : CM2.Code) (v : CM2.Point) :
    let F := Pair.build Interpreter.E.diagram
      (glyphs Interpreter.controls Interpreter.symbols)
      (letters Interpreter.controls Interpreter.symbols)
      (states Interpreter.controls Interpreter.symbols)
      .last .last P start
    Plain F.d (F.q (M,v)) [F.pattern] ↔ CM2.Terminates M v :=
  Pair.computed _ P.alphabet (ordinary P) positive (M,v)

end JCA.Repeated.Universal

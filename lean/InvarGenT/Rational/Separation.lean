import InvarGenT.Rational.Algebra
import InvarGenT.Rational.Hidden

namespace InvarGenT.Rational.Q2

/-- A concrete instance of the two interpretations. The larger axis
    contains √2, its rational submodel does not, and an existential
    type variable can carry the same problematic witness. -/
theorem separation :
    (Controls.root 2).Sat model ∧
    ¬ (Controls.root 2).Sat model.fractions ∧
    (Hidden.hidden (Controls.root 2)).Valid model ∧
    ¬ (Hidden.hidden (Controls.root 2)).Sat model.fractions ∧
    Controls.nonnegative.Valid model.fractions ∧
    ¬ (Controls.root (-1)).Sat model ∧
    (Hidden.hidden Hidden.twice).Valid model.fractions := by
  have existsRoot : ∃ v, model.prod v v = model.cast 2 := ⟨inject Quad.root,root⟩
  have arithmetic := Controls.two_readings model existsRoot
  have typed := Hidden.type_witness model existsRoot
  exact ⟨arithmetic.1,arithmetic.2.1,typed.1,typed.2.1,
    (Controls.universal model positive).2.1,(Controls.negative model positive).1,
    (Hidden.linear_neighbour model).2⟩

/-- Even an exact solver for the larger axis would give a wrong
    satisfiability answer on the rational axis without a guard. -/
theorem guard_needed :
    Accurate ((Controls.root 2).Sat model) .sat ∧
    ¬ Accurate ((Controls.root 2).Sat model.fractions) .sat ∧
    (Controls.root 2).facts.filter .sat = .unknown :=
  ⟨separation.1,separation.2.1,by decide⟩

end InvarGenT.Rational.Q2

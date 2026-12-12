import JCA.Repeated.Measure

namespace JCA.Repeated.Universal
open History Binary Stacks Interpreter Branching Size Colouring

variable {A U S : Type} [DecidableEq A] [DecidableEq U] {r : S → Nat}
  (D : Diagram A View U) (as : Cover A) (bs : Cover View) (us : Cover U)
  (P : Padding r)

/-- The bounds count all written nodes of the varying equation.
    The fixed premise and example would add a constant to both sides. -/
def Linear (F : Indexed Instance r) :=
  ∃ b c : Nat, ∀ x,
    b + length x ≤ written (F.family.conclusion x) ∧
    written (F.family.conclusion x) ≤ b + length x * c

theorem linear_build : Linear (Indexed.build D as bs us P start) := by
  let F := Indexed.build D as bs us P start
  let ls := History.letters as bs us
  let rs := D.table as us
  refine ⟨written (F.family.conclusion empty),bill ls rs symbols.items * r P.f,?_⟩
  intro x
  have cost : written (F.family.conclusion x) =
      written (F.family.conclusion empty) + bill ls rs (symbolsOf x) * r P.f :=
    extra D as bs us P start (on_input ls rs x)
  change _ ≤ written (F.family.conclusion x) ∧ written (F.family.conclusion x) ≤ _
  rw [cost,← Nat.mul_assoc]
  obtain ⟨lo,hi⟩ := bounds ls rs (symbolsOf x)
  refine ⟨Nat.add_le_add_left (Nat.le_trans lo ?_) _,Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _⟩
  exact Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le (by decide : 0 < 2) P.branch)

theorem linear : Linear (Indexed.build Interpreter.E.diagram
      (glyphs controls symbols) (letters controls symbols) (states controls symbols) P start) :=
  linear_build _ _ _ _ _

end JCA.Repeated.Universal

import JCA.Repeated.Measure

namespace JCA.Repeated.Universal
open History Binary Stacks Interpreter Branching Size Colouring

variable {A U S : Type} [DecidableEq A] [DecidableEq U] {r : S → Nat}

/-- The bounds count all written nodes of the varying equation.
    The fixed premise and example would add a constant to both sides. -/
def WrittenLinear {X : Type} (length : X → Nat) (F : Indexed X r) :=
  ∃ b c : Nat, ∀ x,
    b + length x ≤ written (F.family.conclusion x) ∧
    written (F.family.conclusion x) ≤ b + length x * c

theorem writtenLinear {X Q B : Type} [DecidableEq Q] [DecidableEq B]
    (D : Diagram A (Letter Q B) U) (as : Cover A) (bs : Cover (Letter Q B)) (us : Cover U)
    (P : Padding r) (start : X → T (Letter Q B)) (empty : X)
    (symbols : Cover B) (symbolsOf : X → List B)
    (chargeInput : ∀ x, let ls := History.letters as bs us
                        let rs := D.table as us
                        mass ls rs (start x) = mass ls rs (start empty) + bill ls rs (symbolsOf x)) :
    WrittenLinear (fun x => (symbolsOf x).length) (Indexed.build D as bs us P start) := by
  let F := Indexed.build D as bs us P start
  let ls := History.letters as bs us
  let rs := D.table as us
  refine ⟨written (F.family.conclusion empty),bill ls rs symbols.items * r P.f,?_⟩
  intro x
  have cost : written (F.family.conclusion x) =
      written (F.family.conclusion empty) + bill ls rs (symbolsOf x) * r P.f :=
    extra D as bs us P start (chargeInput x)
  change _ ≤ written (F.family.conclusion x) ∧ written (F.family.conclusion x) ≤ _
  rw [cost,← Nat.mul_assoc]
  obtain ⟨lo,hi⟩ := bounds ls rs symbols (symbolsOf x)
  refine ⟨Nat.add_le_add_left (Nat.le_trans lo ?_) _,Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _⟩
  exact Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le (by decide : 0 < 2) P.branch)

def Linear (F : Indexed Instance r) := WrittenLinear length F

variable (D : Diagram A View U) (as : Cover A) (bs : Cover View) (us : Cover U) (P : Padding r)

theorem linear_build : Linear (Indexed.build D as bs us P start) :=
  writtenLinear D as bs us P start empty symbols symbolsOf (on_input _ _)

theorem linear : Linear (Indexed.build Interpreter.E.diagram
      (glyphs controls symbols) (letters controls symbols) (states controls symbols) P start) :=
  linear_build _ _ _ _ _

end JCA.Repeated.Universal

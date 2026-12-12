import JCA.Repeated.Termination
import JCA.Repeated.Template

/- The indexed construction records the actual template. Its dimension
   is carried as a field so large finite covers need not be evaluated
   during type checking. -/
namespace JCA.Repeated
open History Binary Branching LinearExamples

structure Indexed (X : Type) {S : Type} (r : S → Nat) where
  width : Nat
  family : Template X r width

namespace Indexed

variable {A B U X S : Type} [DecidableEq A] [DecidableEq B] [DecidableEq U] {r : S → Nat}
  (D : Diagram A B U) (as : Cover A) (bs : Cover B) (us : Cover U)
  (P : Padding r) (input : X → T B)

def build : Indexed X r :=
  ⟨_,(D.system as bs us).template P (fun x => Diagram.first (input x)) D.second⟩

def Correct (F : Indexed X r) (accepts : X → Prop) :=
  ∀ x, (F.family.Asked x ↔ accepts x) ∧ F.family.Shape x ∧ F.family.Split x ∧
    (F.family.Top x ↔ accepts x) ∧ (F.family.Two x ↔ accepts x)

theorem correct (base : A) (accepts : X → Prop)
    (h : ∀ x, D.Shift (input x) ↔ accepts x) :
    (build D as bs us P input).Correct accepts := by
  intro x
  let R := D.system as bs us
  let s : X → Diagram.Goal A B U := fun x => Diagram.first (input x)
  have equiv := (D.source as bs us base (input x)).trans (h x)
  exact ⟨(R.template_asked P s D.second x).trans equiv,
    R.template_shape P s D.second x,R.template_split P s D.second x,
    (R.template_top P s D.second x).trans equiv,(R.template_two P s D.second x).trans equiv⟩

end Indexed

namespace Universal
open Stacks

abbrev Instance := CM2.Code × CM2.Point
def accepts (x : Instance) := CM2.Terminates x.1 x.2
def start (x : Instance) := visible (Interpreter.input x.1 x.2)

variable {S : Type} {r : S → Nat} (P : Padding r)

/-- A fixed term translation. Its only varying input is the program
    tape with the three initial numbers. All three covers are fixed. -/
theorem reduction :
    (Indexed.build Interpreter.E.diagram
      (glyphs Interpreter.controls Interpreter.symbols)
      (letters Interpreter.controls Interpreter.symbols)
      (states Interpreter.controls Interpreter.symbols) P start).Correct accepts :=
  Indexed.correct _ _ _ _ _ _ .last _ (fun x => Interpreter.fixed_shift x.1 x.2)

include P in
/-- The program itself is now part of the input. The example, premise,
    and public dimension are independent of the entire CM2 instance. -/
theorem fixed :
    ∃ p, ∃ F : Template Instance r p, ∀ M v,
      (Prefix (Repeated.U 6 p) F.premise (F.conclusion (M,v)) [F.exampleTree] ↔
        CM2.Terminates M v) ∧ F.Shape (M,v) ∧ F.Split (M,v) := by
  let F := Indexed.build Interpreter.E.diagram
    (glyphs Interpreter.controls Interpreter.symbols)
    (letters Interpreter.controls Interpreter.symbols)
    (states Interpreter.controls Interpreter.symbols) P start
  refine ⟨F.width,F.family,?_⟩
  intro M v
  have h := reduction P (M,v)
  exact ⟨h.1,h.2.1,h.2.2.1⟩

end Universal
end JCA.Repeated

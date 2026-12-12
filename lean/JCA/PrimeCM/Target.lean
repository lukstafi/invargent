import JCA.PrimeCM.Reduction
import JCA.PrimeCM.Tape
import JCA.Turing.Program

namespace JCA.PrimeCM
open Repeated.CM2

variable {Q A : Type} [DecidableEq Q] [DecidableEq A] (M : Turing.Machine Q A)
  (qs : Binary.Cover Q) (letters : Binary.Cover A)

/-- The machine determines the numbered code. The word changes
    only the starting register values. -/
def binary : Code := emit (Tape.compile M letters) (Tape.states qs letters.items.length)
  (.pop M.initial false 0)

def input (w : List A) : Point :=
  enter (Tape.states qs letters.items.length) (Tape.enter M letters w)

theorem registers (w : List A) :
    (input M qs letters w).state = (input M qs letters []).state ∧
    (input M qs letters w).left = 3^((Stacks.Codec.ofCover letters).pack w) ∧
    (input M qs letters w).right = 0 := by
  refine ⟨rfl,?_,rfl⟩
  change pack 0 ((Stacks.Codec.ofCover letters).pack w) 0 = _
  simp [pack]

theorem tape_iff (w : List A) :
    Terminates (binary M qs letters) (input M qs letters w) ↔
      (Tape.compile M letters).Halts (Tape.enter M letters w) :=
  reduction _ _ _ _

theorem turing (w : List A) :
    Terminates (binary M qs letters) (input M qs letters w) ↔ M.Halts w :=
  (tape_iff M qs letters w).trans (Tape.reduction M letters w)

def instanceOf (p : Turing.Diagonal.Program) : Code × Point :=
  (binary p.machine p.statesCover p.alphabet,
    input p.machine p.statesCover p.alphabet (p.word p.encode))

theorem self_iff (p : Turing.Diagonal.Program) :
    Terminates (instanceOf p).1 (instanceOf p).2 ↔ p.Self :=
  turing p.machine p.statesCover p.alphabet (p.word p.encode)

end JCA.PrimeCM

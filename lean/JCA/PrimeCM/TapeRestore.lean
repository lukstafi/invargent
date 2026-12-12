import JCA.PrimeCM.TapeCode

namespace JCA.PrimeCM.Tape
open Turing

variable {Q A S : Type}
  {P : Program S} {x y z : S} {left : Bool} {a t c : Nat}

theorem inc_step (h : P.code x = inc left y) :
    P.next (pose left x a t c) = some (pose left y (a+1) t c) := by
  cases left <;> simp [Program.next,pose,h,inc,Instruction.next]

theorem zero_step (h : P.code x = test left y z) :
    P.next (pose left x 0 t c) = some (pose left y 0 t c) := by
  cases left <;> simp [Program.next,pose,h,test,Instruction.next]

theorem dec_step (h : P.code x = test left y z) :
    P.next (pose left x (a+1) t c) = some (pose left z a t c) := by
  cases left <;> simp [Program.next,pose,h,test,Instruction.next]

variable [DecidableEq A] (M : Machine Q A) (letters : Binary.Cover A)
abbrev Steps := Trace (compile M letters)

/-- Transfer C back into the active stack. The destination in control
    depends on whether C holds a quotient or a product. -/
theorem restore (q : Q) (task : Task) (i : Value letters) (a t c : Nat) :
    Steps M letters (pose (active task) (.restore q task i) a t c)
      (pose (active task) (finish M letters q task i) (a+c) t 0) := by
  induction c generalizing a with
  | zero => exact .one rfl
  | succ c ih =>
    have h := ih (a+1)
    rw [show a+1+c = a+c.succ by omega] at h
    refine .more (y := pose (active task) (.give q task i) a t c) rfl (.more ?_ h)
    exact inc_step rfl

end JCA.PrimeCM.Tape

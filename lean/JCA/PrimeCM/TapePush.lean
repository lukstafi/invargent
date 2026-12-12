import JCA.PrimeCM.TapeRestore

namespace JCA.PrimeCM.Tape
open Turing

variable {Q A : Type} [DecidableEq A]
  (M : Machine Q A) (letters : Binary.Cover A)

theorem pump (q : Q) (d : Dir) (i j : Value letters) (a t c : Nat) :
    Steps M letters (pose (side d) (.pump q d i j) a t c)
      (pose (side d) (.push q d i) a t (c+j.val+1)) := by
  induction j using Fin.induction generalizing c with
  | zero =>
    have eq : again q d i 0 = .push q d i := by simp [again]
    refine .one ?_
    simp [Program.next,compile,Instruction.next,eq,pose]
  | succ j ih =>
    have eq : again q d i j.succ = .pump q d i j.castSucc := by
      simp [again,down]
      rfl
    have h := ih (c+1)
    rw [show c+1+j.castSucc.val+1 = c+j.succ.val+1 by simp; omega] at h
    refine .more ?_ h
    simp [Program.next,compile,Instruction.next,eq,pose]

/-- Multiply the active stack by the radix, collecting the result in C. -/
theorem multiply (q : Q) (d : Dir) (i : Value letters) (a t c : Nat) :
    Steps M letters (pose (side d) (.push q d i) a t c)
      (pose (side d) (.restore q (.inr d) i) 0 t (c+(letters.items.length+1)*a)) := by
  induction a generalizing c with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero]
    exact .one (zero_step (z := .pump q d i (full letters.items.length)) rfl)
  | succ a ih =>
    have start := pump M letters q d i (full letters.items.length) a t c
    have h := ih (c+letters.items.length+1)
    rw [show c+letters.items.length+1+(letters.items.length+1)*a =
      c+(letters.items.length+1)*a.succ by rw [Nat.mul_succ]; omega] at h
    refine .more ?_ (start.trans h)
    exact dec_step (y := .restore q (.inr d) i) rfl

theorem add (q : Q) (d : Dir) (i : Value letters) (a t : Nat) :
    Steps M letters (pose (side d) (.add q d i) a t 0)
      (pose (side d) (resume q d) (a+i.val) t 0) := by
  induction i using Fin.induction generalizing a with
  | zero => exact .one rfl
  | succ i ih =>
    have h := ih (a+1)
    rw [show a+1+i.castSucc.val = a+i.succ.val by simp; omega] at h
    refine .more ?_ h
    apply inc_step
    simp [compile,down]
    rfl

theorem push (q : Q) (d : Dir) (b : A) (xs : List A) (t : Nat) :
    Steps M letters
      (pose (side d) (.push q d (digit letters b)) ((codec letters).pack xs) t 0)
      (pose (side d) (resume q d) ((codec letters).pack (b::xs)) t 0) := by
  let a := (codec letters).pack xs
  let r := (letters.items.length+1)*a
  have start := multiply M letters q d (digit letters b) a t 0
  have back := restore M letters q (.inr d) (digit letters b) 0 t r
  rw [Nat.zero_add] at start back
  exact (start.trans back).trans (add M letters q d (digit letters b) r t)

end JCA.PrimeCM.Tape

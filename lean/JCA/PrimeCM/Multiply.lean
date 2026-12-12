import JCA.PrimeCM.Flow

namespace JCA.PrimeCM
open State

variable {Q : Type} (P : Program Q) (u : Q) (k : Digit) (q : Q)

theorem plus_path (j : Digit) (a b : Nat) :
    Flow (compile P u) ⟨plus k q j,a,b⟩ ⟨scale k q,a+j.val,b⟩ := by
  obtain ⟨j,lt⟩ := j
  induction j generalizing a with
  | zero => exact .refl _
  | succ j ih =>
    have prev := ih (a+1) (by omega)
    change Flow (compile P u) _ ⟨scale k q,a+1+j,b⟩ at prev
    rw [show a+1+j = a+j.succ by omega] at prev
    refine .step ?_ prev
    have eq : (⟨j+1,lt⟩ : Digit) - 1 = ⟨j,by omega⟩ := by
      apply Fin.ext
      simp [Fin.sub_def]
      omega
    simp [compile,Repeated.Program.next,plus,code,Repeated.Instruction.next,eq]

theorem scale_path (a b : Nat) :
    Flow (compile P u) ⟨scale k q,a,b⟩ ⟨main q,a+k.val*b,0⟩ := by
  induction b generalizing a with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero]
    exact .step rfl (.refl _)
  | succ b ih =>
    have prev := ih (a+k.val)
    rw [show a+k.val+k.val*b = a+k.val*b.succ by rw [Nat.mul_succ]; omega] at prev
    refine .step ?_ ((plus_path P u k q k a b).trans prev)
    rfl

theorem drain_path (a b : Nat) :
    Flow (compile P u) ⟨drain k q,a,b⟩ ⟨scale k q,0,b+a⟩ := by
  induction a generalizing b with
  | zero => exact .step rfl (.refl _)
  | succ a ih =>
    have prev := ih (b+1)
    rw [show b+1+a = b+a.succ by omega] at prev
    refine .step (y := ⟨send k q,a,b⟩) rfl (.step ?_ prev)
    rfl

theorem multiply (a : Nat) :
    Flow (compile P u) ⟨drain k q,a,0⟩ ⟨main q,k.val*a,0⟩ := by
  have h := (drain_path P u k q a 0).trans (scale_path P u k q 0 (0+a))
  simpa only [Nat.zero_add] using h

end JCA.PrimeCM

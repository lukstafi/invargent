import JCA.PrimeCM.Multiply

namespace JCA.PrimeCM
open State

variable {Q : Type} (P : Program Q) (u : Q) (k : Digit) (z p : Q)

/-- Scan one unit at a time. The right register counts full groups,
    and the current partial group lives in finite control. -/
theorem scan (a b : Nat) (r : Digit) (lt : r.val < k.val) :
    ∃ (d : Digit) (m : Nat), d.val < k.val ∧ a + k.val*b + r.val = k.val*m + d.val ∧
      Flow (compile P u) ⟨divide k z p r,a,b⟩ ⟨divide k z p d,0,m⟩ := by
  induction a generalizing b r with
  | zero => exact ⟨r,b,lt,by omega,.refl _⟩
  | succ a ih =>
    by_cases eq : r.val+1 = k.val
    · obtain ⟨d,m,h,e,t⟩ := ih (b+1) 0 (by simp; omega)
      refine ⟨d,m,h,?_,.step (y := ⟨bump k z p,a,b⟩) ?_ (.step ?_ t)⟩
      · rw [Nat.mul_succ] at e
        simp only [Fin.val_zero] at e
        omega
      · simp [Repeated.Program.next,compile,code,Repeated.Instruction.next,eq]
      · rfl
    · have val : (r+1).val = r.val+1 := by
        simp only [Fin.val_add]
        change (r.val + 1) % 6 = r.val+1
        exact Nat.mod_eq_of_lt (by omega)
      obtain ⟨d,m,h,e,t⟩ := ih b (r+1) (by omega)
      refine ⟨d,m,h,by omega,.step ?_ t⟩
      simp [Repeated.Program.next,compile,code,Repeated.Instruction.next,eq]

theorem quotient (a : Nat) (pos : 0 < k.val) :
    Flow (compile P u) ⟨divide k z p 0,k.val*a,0⟩ ⟨main p,a,0⟩ := by
  obtain ⟨d,m,h,e,t⟩ := scan P u k z p (k.val*a) 0 0 pos
  simp only [Nat.mul_zero,Nat.add_zero,Fin.val_zero] at e
  have rem := congrArg (· % k.val) e
  simp [Nat.mul_add_mod,Nat.mod_eq_of_lt h] at rem
  have md : d.val = 0 := by omega
  rw [md,Nat.add_zero] at e
  obtain rfl := Nat.eq_of_mul_eq_mul_left pos e
  have q := scale_path P u 1 p 0 a
  simp only [show (1 : Digit).val = 1 from rfl,Nat.one_mul,Nat.zero_add] at q
  refine t.trans (.step ?_ q)
  simp [Repeated.Program.next,compile,code,Repeated.Instruction.next,md]

theorem remainder (a : Nat) (pos : 0 < k.val) (nz : a % k.val ≠ 0) :
    Flow (compile P u) ⟨divide k z p 0,a,0⟩ ⟨main z,a,0⟩ := by
  obtain ⟨d,m,h,e,t⟩ := scan P u k z p a 0 0 pos
  simp only [Nat.mul_zero,Nat.add_zero,Fin.val_zero] at e
  have rem := congrArg (· % k.val) e
  simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt h] at rem
  have md : d.val ≠ 0 := by omega
  have q := (plus_path P u k z d 0 m).trans (scale_path P u k z (0+d.val) m)
  rw [show 0+d.val+k.val*m = a by omega] at q
  refine t.trans (.step ?_ q)
  simp [Repeated.Program.next,compile,code,Repeated.Instruction.next,md]

end JCA.PrimeCM

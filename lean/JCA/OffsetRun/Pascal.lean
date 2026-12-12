import Std

namespace JCA.OffsetRun.Primes

/-- Pascal's triangle with the distances to the two edges as indices. -/
def bin : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | a+1, b+1 => bin (a+1) b + bin a (b+1)

@[simp] theorem right (a : Nat) : bin a 0 = 1 := by cases a <;> rw [bin]
@[simp] theorem left (b : Nat) : bin 0 b = 1 := by rw [bin]

theorem step (a b : Nat) : bin (a+1) (b+1) = bin (a+1) b + bin a (b+1) := by rw [bin]

theorem positive (a b : Nat) : 0 < bin a b := by
  induction a generalizing b with
  | zero => simp
  | succ a ih =>
    cases b with
    | zero => simp
    | succ b => rw [bin]; exact Nat.lt_of_lt_of_le (ih _) (Nat.le_add_left ..)

theorem bound (a b : Nat) : bin a b ≤ 2^(a+b) := by
  induction a generalizing b with
  | zero => simp only [left,right]; exact Nat.two_pow_pos _
  | succ a ih =>
    induction b with
    | zero => simp only [left,right]; exact Nat.two_pow_pos _
    | succ b h =>
      rw [bin,Nat.add_succ (a+1),Nat.pow_succ,Nat.mul_two]
      exact Nat.add_le_add h (by rw [show a+1+b = a+(b+1) by omega]; exact ih _)

theorem middle (a : Nat) : 2^a ≤ bin a a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have l : bin a a ≤ bin (a+1) a := by
      cases a with
      | zero => simp
      | succ a => rw [step (a+1) a]; exact Nat.le_add_left ..
    have r : bin a a ≤ bin a (a+1) := by
      cases a with
      | zero => simp
      | succ a => rw [step a (a+1)]; exact Nat.le_add_right ..
    rw [bin,Nat.pow_succ,Nat.mul_two]
    exact Nat.add_le_add (Nat.le_trans ih l) (Nat.le_trans ih r)

/-- Move one step along a row. -/
theorem move (a b : Nat) : (a+1)*bin (a+1) b = (b+1)*bin a (b+1) := by
  induction a generalizing b with
  | zero =>
    induction b with
    | zero => simp
    | succ b ih =>
      rw [step 0 b,Nat.mul_add,ih]
      simp
  | succ a ih =>
    induction b with
    | zero =>
      have := ih 0
      rw [step a 0]
      simp only [right,Nat.one_mul,Nat.mul_one] at this ⊢
      omega
    | succ b h =>
      have v := ih (b+1)
      rw [step (a+1) b,step a (b+1)]
      simp only [Nat.succ_mul,Nat.mul_add] at h v ⊢
      omega

theorem diagonal (a b : Nat) : (b+1)*bin (a+1) (b+1) = (a+1+(b+1))*bin (a+1) b := by
  rw [bin,Nat.mul_add,← move,Nat.add_mul (a+1),Nat.add_comm]

end JCA.OffsetRun.Primes

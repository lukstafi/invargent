import Std

namespace JCA.PrimeCM

/-- The exponents store the three counters. Multiplication increments
    one register while leaving the other two unchanged. -/
def pack (a b c : Nat) : Nat := 2^a * 3^b * 5^c

theorem incA (a b c : Nat) : pack (a+1) b c = 2 * pack a b c := by
  simp only [pack,Nat.pow_succ',Nat.mul_assoc]

theorem incB (a b c : Nat) : pack a (b+1) c = 3 * pack a b c := by
  simp only [pack,Nat.pow_succ',Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

theorem incC (a b c : Nat) : pack a b (c+1) = 5 * pack a b c := by
  simp only [pack,Nat.pow_succ',Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

/-- Each zero test reduces to a remainder test on the packed word. -/
theorem zeroA (b c : Nat) : pack 0 b c % 2 ≠ 0 := by
  induction c with
  | zero =>
    induction b with
    | zero => decide
    | succ b ih => rw [incB]; omega
  | succ c ih => rw [incC]; omega

theorem zeroB (a c : Nat) : pack a 0 c % 3 ≠ 0 := by
  induction c with
  | zero =>
    induction a with
    | zero => decide
    | succ a ih => rw [incA]; omega
  | succ c ih => rw [incC]; omega

theorem zeroC (a b : Nat) : pack a b 0 % 5 ≠ 0 := by
  induction b with
  | zero =>
    induction a with
    | zero => decide
    | succ a ih => rw [incA]; omega
  | succ b ih => rw [incB]; omega

end JCA.PrimeCM

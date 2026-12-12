import Std

namespace JCA.Polynomial

/-- A compositional upper bound. Evaluating a polynomial with
    nonnegative coefficients at one gives the sum of its coefficients. -/
structure Growth (f : Nat → Nat) where
  degree : Nat
  le : ∀ l, f l ≤ f 1 * (l+1)^degree

def constant (c : Nat) : Growth (fun _ => c) := ⟨0,by simp⟩
def linear : Growth (fun l => l) := ⟨1,by simp⟩

variable {f g : Nat → Nat}

theorem Growth.raise (a : Growth f) {d : Nat} (h : a.degree ≤ d) (l : Nat) :
    f l ≤ f 1 * (l+1)^d :=
  Nat.le_trans (a.le l) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos l) h))

def plus (a : Growth f) (b : Growth g) : Growth (fun l => f l + g l) :=
  ⟨max a.degree b.degree,fun l => by
    rw [Nat.add_mul]
    exact Nat.add_le_add (a.raise (Nat.le_max_left ..) l) (b.raise (Nat.le_max_right ..) l)⟩

def times (a : Growth f) (b : Growth g) : Growth (fun l => f l * g l) :=
  ⟨a.degree + b.degree,fun l => by
    rw [Nat.pow_add,Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul (a.le l) (b.le l)⟩

def square (a : Growth f) : Growth (fun l => f l ^ 2) :=
  ⟨a.degree + a.degree,fun l => by simpa only [Nat.pow_two] using (times a a).le l⟩

end JCA.Polynomial


namespace JCA.Polynomial

/-- A constructive choice of parameter defeating any proposed
    coefficient and degree, even with the shifted argument n+1. -/
theorem outrun (c d : Nat) : ∃ n : Nat, c * (n+1)^d < 2^n := by
  let m := c + d + d + 2
  have left : c + (m+m+1)*d ≤ m*m := by
    have h : c + (m+m+1)*d = m*(d+d) + c + d := by
      rw [Nat.add_mul,Nat.add_mul,Nat.mul_add]; omega
    rw [h]
    conv => rhs; rhs; rw [show m = c + d + d + 2 from rfl]
    simp only [Nat.mul_add,Nat.mul_two]
    unfold m
    omega
  have growth : m*m < 2^(m+m) := by
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt Nat.lt_two_pow_self Nat.lt_two_pow_self
  refine ⟨2^(m+m),?_⟩
  have step : 2^(m+m)+1 ≤ 2^(m+m+1) := by
    rw [Nat.pow_succ]; have := Nat.two_pow_pos (m+m); omega
  have le := Nat.mul_le_mul (Nat.le_of_lt (Nat.lt_two_pow_self (n := c)))
    (Nat.pow_le_pow_left step d)
  rw [← Nat.pow_mul,← Nat.pow_add] at le
  apply Nat.lt_of_le_of_lt le
  have one (a b : Nat) (lt : a < b) : 2^a < 2^b := by
    apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right Nat.zero_lt_two lt)
    rw [Nat.pow_succ]
    have := Nat.two_pow_pos a
    omega
  exact one _ _ (Nat.lt_of_le_of_lt left growth)

end JCA.Polynomial

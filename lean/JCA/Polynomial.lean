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

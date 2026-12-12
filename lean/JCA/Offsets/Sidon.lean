import Std

namespace JCA.Offsets
variable {n a b c d : Nat}

/-- Encode the first two moments in one integer. The base keeps
    the sum of two squares in the low digit. -/
def radix (n : Nat) := n*n + n*n + 1
def mark (n x : Nat) := x * radix n + x*x

theorem split {x y u v m : Nat} (h : x*m+u = y*m+v) (hu : u < m) (hv : v < m) :
    x = y ∧ u = v := by
  have le (i j : Nat) (lt : i < j) : i*m + m ≤ j*m := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right m lt
  have eq : x = y := by
    rcases Nat.lt_trichotomy x y with l|e|g
    · have := le _ _ l; omega
    · exact e
    · have := le _ _ g; omega
  subst y
  exact ⟨rfl,by omega⟩

theorem low (ha : a ≤ n) (hb : b ≤ n) : a*a + b*b < radix n :=
  Nat.lt_succ_of_le (Nat.add_le_add (Nat.mul_le_mul ha ha) (Nat.mul_le_mul hb hb))

theorem inj (ha : a ≤ n) (hb : b ≤ n) (h : mark n a = mark n b) : a = b := by
  have one := low ha (Nat.zero_le _)
  have two := low hb (Nat.zero_le _)
  exact (split h (by simpa using one) (by simpa using two)).1

private theorem moments (sum : a + d = b + c) (sq : a*a + d*d = b*b + c*c)
    (lt : a < b) : a = c ∧ b = d := by
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  have pos : k > 0 := by omega
  have eq' : d = c+k := by omega
  rw [eq,eq'] at sq
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm k] at sq
  have same : a*k = c*k := by omega
  have := Nat.mul_right_cancel pos same
  omega

/-- Two different marks determine their ordered difference uniquely.
    This is the Sidon property in additive form. -/
theorem sidon (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n) (hd : d ≤ n)
    (diff : a ≠ b) (eq : mark n a + mark n d = mark n b + mark n c) :
    a = c ∧ b = d := by
  have e : (a+d)*radix n + (a*a+d*d) = (b+c)*radix n + (b*b+c*c) := by
    unfold mark at eq
    rw [Nat.add_mul,Nat.add_mul]
    omega
  obtain ⟨sum,sq⟩ := split e (low ha hd) (low hb hc)
  by_cases lt : a < b
  · exact moments sum sq lt
  · have h := moments sum.symm sq.symm (show b < a by omega)
    exact h.symm

end JCA.Offsets

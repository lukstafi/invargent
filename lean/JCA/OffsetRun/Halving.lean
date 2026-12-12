import JCA.OffsetRun.Lcm

namespace JCA.OffsetRun.Primes
variable {a b i m : Nat}

/-- For i in the upper half, successive applications of Pascal
    reduce the divisibility claim to a diagonal identity. -/
theorem high (a b : Nat) (ha : a ≤ m) (hb : b ≤ m) (hi : m < i) (le : i ≤ a+b) :
    i ∣ common m * bin a b := by
  induction a generalizing b with
  | zero => omega
  | succ a ih =>
    induction b with
    | zero => omega
    | succ b ihb =>
      rcases Nat.eq_or_lt_of_le le with rfl|lt
      · obtain ⟨t,eq⟩ := divides (Nat.succ_pos b) hb
        rw [eq,Nat.mul_comm _ t,Nat.mul_assoc,diagonal]
        exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right ..) _
      · rw [step,Nat.mul_add]
        exact Nat.dvd_add (ihb (by omega) (by omega)) (ih _ (by omega) hb (by omega))

theorem split (ha : b ≤ a) : common (a+b) ≤ common a * bin a b := by
  apply Nat.le_of_dvd (Nat.mul_pos (common_pos a) (positive a b))
  apply least
  intro k pos h
  rcases (show k ≤ a ∨ a < k by omega) with le|hi
  · exact Nat.dvd_mul_right_of_dvd (divides pos le) _
  · exact high a b (Nat.le_refl _) ha hi h

theorem upper (n : Nat) : common n ≤ 2^(3*n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n < 2
    · match n with
      | 0 => decide
      | 1 => decide
      | _+2 => omega
    let a := (n+1)/2
    let b := n/2
    have e : a+b = n := by unfold a b; omega
    have h : b ≤ a := by unfold a b; omega
    calc
      common n = common (a+b) := congrArg _ e.symm
      _ ≤ common a * bin a b := split h
      _ ≤ 2^(3*a) * 2^(a+b) := Nat.mul_le_mul (ih a (by unfold a; omega)) (bound a b)
      _ ≤ _ := by
        rw [← Nat.pow_add]
        apply Nat.pow_le_pow_right (by decide)
        unfold a b
        omega

end JCA.OffsetRun.Primes

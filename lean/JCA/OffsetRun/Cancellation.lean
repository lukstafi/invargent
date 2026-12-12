import JCA.OffsetRun.Search

namespace JCA.OffsetRun.Primes
variable {p d m q a b : Nat}

/-- A nonzero multiplier smaller than a prime cannot remove the
    prime from a divisibility requirement. -/
theorem cancel (hp : Prime p) (hd : 0 < d) (small : d < p) (h : p ∣ d*m) : p ∣ m := by
  have gcd : Nat.gcd d p = 1 := by
    have dv := Nat.gcd_dvd_left d p
    have le := Nat.le_of_dvd hd dv
    have positive : 0 < Nat.gcd d p := Nat.pos_of_dvd_of_pos dv hd
    apply Classical.byContradiction
    intro e
    exact hp.2 _ (by omega) (by omega) (Nat.gcd_dvd_right d p)
  have eq := Nat.gcd_mul_lcm d p
  rw [gcd,Nat.one_mul] at eq
  have both := Nat.lcm_dvd (Nat.dvd_mul_right d m) h
  rw [eq] at both
  exact Nat.dvd_of_mul_dvd_mul_left hd both

theorem cancel_square (hp : Prime p) (hd : 0 < d) (small : d < p) (h : p*p ∣ d*m) :
    p*p ∣ m := by
  have dvd := cancel hp hd small (m := m) (Nat.dvd_trans (Nat.dvd_mul_right ..) h)
  obtain ⟨t,rfl⟩ := dvd
  rw [Nat.mul_left_comm] at h
  have e := cancel hp hd small (Nat.dvd_of_mul_dvd_mul_left (Nat.lt_trans hd small) h)
  exact Nat.mul_dvd_mul (Nat.dvd_refl _) e

theorem difference (q a b : Nat) (eq : a % q = (a+b) % q) : q ∣ b := by
  have l := Nat.mod_add_div a q
  have r := Nat.mod_add_div (a+b) q
  rw [← eq] at r
  suffices q ∣ q*((a+b)/q) - q*(a/q) by
    rwa [show q*((a+b)/q) - q*(a/q) = b by omega] at this
  exact Nat.dvd_sub (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..)

private theorem ordered (hp : Prime p) (hd : 0 < d) (small : d < p)
    (z : Nat) (le : a ≤ b) (hb : b < p*p)
    (eq : (z+d*a) % (p*p) = (z+d*b) % (p*p)) : a = b := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.mul_add,← Nat.add_assoc] at eq
  have h := cancel_square hp hd small (difference _ _ _ eq)
  by_cases pos : 0 < t
  · have := Nat.le_of_dvd pos h
    omega
  · omega

theorem residue (hp : Prime p) (hd : 0 < d) (small : d < p)
    (z : Nat) (ha : a < p*p) (hb : b < p*p)
    (eq : (z+d*a) % (p*p) = (z+d*b) % (p*p)) : a = b := by
  rcases Nat.le_total a b with le|le
  · exact ordered hp hd small z le hb eq
  · exact (ordered hp hd small z le ha eq.symm).symm

end JCA.OffsetRun.Primes

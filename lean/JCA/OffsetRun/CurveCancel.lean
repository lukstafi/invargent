import JCA.OffsetRun.Cancellation

namespace JCA.OffsetRun.Primes
variable {p d a b z : Nat}

private theorem ordered_mod (hp : Prime p) (hd : 0 < d) (small : d < p) (le : a ≤ b)
    (eq : (z+d*a) % p = (z+d*b) % p) : a % p = b % p := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.mul_add,← Nat.add_assoc] at eq
  have h := cancel hp hd small (difference _ _ _ eq)
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd h,Nat.add_zero,Nat.mod_mod]

theorem scale_mod (hp : Prime p) (hd : 0 < d) (small : d < p)
    (eq : (z+d*a) % p = (z+d*b) % p) : a % p = b % p := by
  rcases Nat.le_total a b with le|le
  · exact ordered_mod hp hd small le eq
  · exact (ordered_mod hp hd small le eq.symm).symm

theorem scale_unique (hp : Prime p) (hd : 0 < d) (small : d < p)
    (ha : a < p) (hb : b < p)
    (eq : (z+d*a) % p = (z+d*b) % p) : a = b := by
  have := scale_mod hp hd small eq
  rwa [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at this

theorem sum_mod {x y : Nat} (eq : a % p = b % p) (h : x % p = y % p) :
    (a+x) % p = (b+y) % p := by
  rw [Nat.add_mod,Nat.add_mod b y,eq,h]

theorem factor_mod (hp : Prime p) (hd : 0 < d) (small : d < p)
    (eq : (d*a) % p = (d*b) % p) : a % p = b % p :=
  scale_mod hp hd small (z := 0) (by simpa using eq)

end JCA.OffsetRun.Primes

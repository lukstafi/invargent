import JCA.OffsetRun.Pascal

namespace JCA.OffsetRun.Primes

def common : Nat → Nat
  | 0 => 1
  | n+1 => Nat.lcm (common n) (n+1)

theorem common_pos (n : Nat) : 0 < common n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have := Nat.gcd_mul_lcm (common n) (n+1)
    have p := Nat.mul_pos ih (Nat.succ_pos n)
    rw [← this] at p
    rw [common]
    exact Nat.pos_of_mul_pos_left p

theorem divides {k n : Nat} (pos : 0 < k) (le : k ≤ n) : k ∣ common n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [common]
    rcases Nat.eq_or_lt_of_le le with rfl|lt
    · exact Nat.dvd_lcm_right ..
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_lcm_left ..)

theorem least {d n : Nat} (h : ∀ i, 0 < i → i ≤ n → i ∣ d) : common n ∣ d := by
  induction n with
  | zero => exact Nat.one_dvd _
  | succ n ih =>
    rw [common]
    exact Nat.lcm_dvd (ih fun i pos le => h i pos (by omega)) (h _ (by omega) (by omega))

/-- The difference of the two reciprocal formulas is the next one.
    Clearing denominators reduces this to two applications of Pascal. -/
theorem reciprocal {d : Nat} (a b : Nat)
    (h : ∀ i, a+1 ≤ i → i ≤ a+1+b → i ∣ d) : (a+1)*bin (a+1) b ∣ d := by
  induction b generalizing a with
  | zero => simpa using h (a+1) (Nat.le_refl _) (by omega)
  | succ b ih =>
    obtain ⟨x,hx⟩ := ih a (fun i lo hi => h i lo (by omega))
    obtain ⟨y,hy⟩ := ih (a+1) (fun i lo hi => h i (by omega) (by omega))
    let t := (a+1)*bin (a+1) (b+1)
    have u : t*(b+1) = (a+1+(b+1))*((a+1)*bin (a+1) b) := by
      unfold t
      rw [Nat.mul_assoc,Nat.mul_comm _ (b+1),diagonal,Nat.mul_left_comm]
    have v : t*(b+1) = (a+1)*((a+2)*bin (a+2) b) := by
      unfold t
      rw [Nat.mul_assoc,Nat.mul_comm _ (b+1),move (a+1) b]
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.succ_pos b)
    refine ⟨x-y,?_⟩
    change (b+1)*d = (b+1)*t*(x-y)
    rw [Nat.mul_sub_left_distrib,Nat.mul_comm (b+1) t,u]
    conv => rhs; rhs; rw [← u,v]
    rw [Nat.mul_assoc,← hx,Nat.mul_assoc (a+1),← hy,Nat.add_mul (a+1) (b+1)]
    omega

theorem lower {k : Nat} (p : 0 < k) : 2^k ≤ common (k+k) := by
  cases k with
  | zero => contradiction
  | succ k =>
    have le := Nat.le_of_dvd (common_pos (k+1+(k+1)))
      (reciprocal k (k+1) (fun i lo hi => divides (by omega) hi))
    exact Nat.le_trans (middle _) (Nat.le_trans (Nat.le_mul_of_pos_left _ p) le)

end JCA.OffsetRun.Primes

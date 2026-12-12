import JCA.OffsetRun.Halving

namespace JCA.OffsetRun.Primes
variable {p n d : Nat}

def Prime (p : Nat) := 1 < p ∧ ∀ i, 1 < i → i < p → ¬i ∣ p

theorem factor (n : Nat) (big : 1 < n) : ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ i, 1 < i ∧ i < n ∧ i ∣ n
    · obtain ⟨i,g,lt,m⟩ := h
      obtain ⟨p,a,b⟩ := ih i lt g
      exact ⟨p,a,Nat.dvd_trans b m⟩
    · exact ⟨n,⟨big,fun i g lt m => h ⟨i,g,lt,m⟩⟩,Nat.dvd_refl n⟩

/-- If all prime factors are at most n, removing one from a composite
    number halves it. Six removals suffice throughout this interval. -/
theorem no_gap (h : ∀ p, Prime p → p ≤ 64*n → p ≤ n) (d : Nat) (hd : d ≤ 6)
    (k : Nat) (hk : 0 < k) (le : k ≤ 2^d*n) : k ∣ common n ^ (d+1) := by
  induction d generalizing k with
  | zero => simpa using divides hk (n := n) (by simpa using le)
  | succ d ih =>
    by_cases big : 1 < k
    · obtain ⟨p,prime,dv⟩ := factor k big
      have cap : 2^(d+1) ≤ 64 := Nat.pow_le_pow_right (by decide : 0 < 2) hd
      have low := h p prime (Nat.le_trans (Nat.le_of_dvd hk dv)
        (Nat.le_trans le (Nat.mul_le_mul_right n cap)))
      obtain ⟨b,rfl⟩ := dv
      have small : b ≤ 2^d*n := by
        have := Nat.mul_le_mul_right b prime.1
        rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc] at le
        omega
      have bp : 0 < b := Nat.pos_of_mul_pos_left hk
      rw [Nat.pow_succ,Nat.mul_comm _ (common n)]
      exact Nat.mul_dvd_mul (divides (by have := prime.1; omega) low) (ih (by omega) _ bp small)
    · rw [show k = 1 by omega]
      exact Nat.one_dvd _

theorem interval (pos : 0 < n) : ∃ p, n < p ∧ p ≤ 64*n ∧ Prime p := by
  apply Classical.byContradiction
  intro miss
  have gap : ∀ p, Prime p → p ≤ 64*n → p ≤ n := by
    intro p hp le
    exact Nat.le_of_not_gt fun lt => miss ⟨p,lt,le,hp⟩
  have lo := lower (k := 32*n) (by omega)
  rw [show 32*n + 32*n = 64*n by omega] at lo
  have hi : common (64*n) ≤ common n ^ 7 :=
    Nat.le_of_dvd (Nat.pow_pos (common_pos n)) (least (no_gap gap 6 (by decide)))
  have top := Nat.pow_le_pow_left (upper n) 7
  rw [← Nat.pow_mul] at top
  have strict := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3*n*7+1 ≤ 32*n by omega)
  rw [Nat.pow_succ] at strict
  have := Nat.two_pow_pos (3*n*7)
  omega

end JCA.OffsetRun.Primes

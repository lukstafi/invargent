import JCA.OffsetRun.Forecast

namespace JCA.OffsetRun
open Offsets
variable {S A : Type} {rank : S → Nat} {m : Nat}

/-- The fourth power term comes from the product of the total number
    of positions and a cubic average tag. -/
theorem quartic (v : Nat) :
    3*tagSum v + 2*v^3 = 3*v^4 + 2*v := by
  rw [tag_sum]
  have h := moments v v
  simp only [radix,Nat.mul_add,Nat.mul_one,Nat.mul_assoc,Nat.pow_succ,Nat.pow_zero,Nat.one_mul] at h ⊢
  omega

theorem tag_lower (v : Nat) : v^4 ≤ 2*tagSum v := by
  rcases v with _|_|v
  · decide
  · decide
  · have le : (v+2)^3 * 2 ≤ (v+2)^4 := by
      rw [Nat.pow_succ (v+2) 3]
      exact Nat.mul_le_mul_left _ (by omega)
    have eq := quartic (v+2)
    change (v+2)^4 ≤ 2*tagSum (v+2)
    omega

theorem eighth (n : Nat) : n^8 ≤ 2*tagSum (span n) := by
  have e : n^2 ≤ span n := by
    rw [Nat.pow_two,span]
    exact Nat.mul_le_mul_left _ (by unfold count; omega)
  rw [show 8 = 2*4 from rfl,Nat.pow_mul]
  exact Nat.le_trans (Nat.pow_le_pow_left e _) (tag_lower _)

variable (s : Words.Signature rank)

theorem forecast_lower (k : Nat) : (satGroups k)^8 ≤ forecast k := by
  have := eighth (satGroups k)
  unfold forecast fixedSize
  omega

theorem written_lower (cs : Words.ThreeSAT.Formula Nat) (alphabet : List S) :
    (62*cs.length+1)^8 ≤ (satExecute s cs).1.size alphabet := by
  rw [forecast_run]
  exact Nat.le_trans (forecast_lower _) (Nat.le_add_left _ _)

end JCA.OffsetRun

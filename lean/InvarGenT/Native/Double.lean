import InvarGenT.Native.Word

namespace InvarGenT.Native

theorem wrap_period (w : Nat) (n : Int) : wrap w (n + 2^(w+1)) = wrap w n := by
  rw [wrap,wrap,BitVec.toInt_ofInt,BitVec.toInt_ofInt]
  simpa only [Int.mul_one, Int.natCast_pow, Int.cast_ofNat_Int] using Int.bmod_add_mul_cancel n (2^(w+1)) 1

/-- Doubling consumes one additional bit. -/
theorem double_fits (w : Nat) (n : Int) : Fits (w+1) (n+n) ↔ Fits w n := by
  unfold Fits
  rw [Int.pow_succ]
  omega

theorem double_negative {w : Nat} {n : Int} (lo : -(2^(w+1)) ≤ n) (hi : n ≤ 0) :
    wrap (w+1) (n+n) = if -(2^w) ≤ n then n+n else n+n + 2^(w+1+1) := by
  have p : (0 : Int) < 2^w := Int.pow_pos (by decide)
  split
  · exact wrap_iff.mpr ((double_fits ..).mpr (by unfold Fits; omega))
  · rw [← wrap_period]
    apply wrap_iff.mpr
    unfold Fits
    rw [Int.pow_succ] at lo
    rw [Int.pow_succ (2 : Int) (w+1),Int.pow_succ]
    omega

/-- Exactly which nonpositive signed words become strictly positive
    under doubling? The smallest word itself becomes zero. -/
theorem double_positive {w : Nat} {n : Int} (lo : -(2^(w+1)) ≤ n) (hi : n ≤ 0) :
    1 ≤ wrap (w+1) (n+n) ↔ -(2^(w+1)) < n ∧ n < -(2^w) := by
  rw [double_negative lo hi, Int.pow_succ (2 : Int) (w+1)]
  split <;> omega

end InvarGenT.Native

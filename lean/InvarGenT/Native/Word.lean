import Std

namespace InvarGenT.Native

/-- w counts the bits below the sign bit. For a 63-bit signed word use w = 62. -/
def Fits (w : Nat) (z : Int) := -(2^w) ≤ z ∧ z < 2^w

instance (w : Nat) (z : Int) : Decidable (Fits w z) := by
  unfold Fits
  infer_instance

def wrap (w : Nat) (z : Int) := (BitVec.ofInt (w+1) z).toInt

theorem wrap_fits (w : Nat) (z : Int) : Fits w (wrap w z) :=
  ⟨BitVec.le_toInt (BitVec.ofInt (w+1) z), BitVec.toInt_lt (w := w+1)⟩

theorem wrap_iff {w : Nat} {z : Int} : wrap w z = z ↔ Fits w z := by
  constructor
  · intro h
    exact h ▸ wrap_fits w z
  · intro h
    exact BitVec.toInt_ofInt_eq_self (w := w+1) (by omega) h.1 h.2

theorem wrap_add (w : Nat) (m n : Int) :
    wrap w (m+n) = (BitVec.ofInt (w+1) m + BitVec.ofInt (w+1) n).toInt := by
  rw [wrap, BitVec.ofInt_add]

theorem wrap_scale (w : Nat) (k m : Int) :
    wrap w (k*m) = (BitVec.ofInt (w+1) k * BitVec.ofInt (w+1) m).toInt := by
  rw [wrap, BitVec.ofInt_mul]

/-- One past the largest signed word is the smallest signed word. -/
theorem overflow (w : Nat) : wrap w (2^w - 1 + 1) = -(2^w) := by
  rw [Int.sub_add_cancel, wrap, BitVec.toInt_ofInt]
  apply Int.bmod_eq_neg
  · exact Int.pow_nonneg (by decide)
  · rw [Nat.pow_succ, Int.natCast_mul, Int.natCast_pow, Int.mul_comm]
    rfl

theorem overflow63 : wrap 62 (4611686018427387903 + 1) = -4611686018427387904 := by
  decide

theorem negation63 : wrap 62 ((-1) * (-4611686018427387904)) = -4611686018427387904 := by
  decide

end InvarGenT.Native

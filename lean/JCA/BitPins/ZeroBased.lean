import JCA.BitPins.Threshold
import JCA.BitPins.Reverse

namespace JCA.BitPins
open LinearExamples
open Partition (Instance)

variable {S : Type} {rank : S → Nat} (M : Markers rank) (R : Instance) (k : Nat)

/-- Number the inputs from zero. One input can now have the all-base
    profile, so the probes alone need not force a fresh parameter. -/
def zeroBased : Paint rank R k := fun i x => M.pin (x.val.testBit i.val)

theorem zero_distinct (room : R.inputs.length ≤ 2^k) :
    Distinguishes R (zeroBased M R k) := by
  intro x y hx hy same
  apply Fin.ext
  exact Maximal.Samples.Bits.same_bits (Nat.lt_of_lt_of_le hx room)
    (Nat.lt_of_lt_of_le hy room) (fun i => M.injective (same i))

theorem zero_reduction (room : R.inputs.length ≤ 2^k) :
    Plain (R.D rank) (R.C rank) (probes M R (zeroBased M R k)) ↔ R.Feasible :=
  distinct_iff M (zero_distinct M R k room)

theorem zero_not_fresh (nonempty : 0 < R.inputs.length) :
    ¬ Forces M R (zeroBased M R k) := by
  intro force
  let x : R.Var := ⟨0,Nat.lt_of_lt_of_le nonempty (Nat.le_add_right _ _)⟩
  obtain ⟨i,ne⟩ := (necessary force).active x nonempty
  exact ne (by rw [zeroBased,show x.val = 0 from rfl,Nat.zero_testBit]; rfl)

/-- The weaker inequality suffices for this specific implication.
    The palette can even omit the base of the complete example. -/
theorem palette_reduction {xs : List (Tree rank)} (nd : xs.Nodup)
    (room : R.inputs.length ≤ xs.length^k) :
    ∃ V : Paint rank R k, Uses R V xs ∧ Independent (coords R.width).items (probes M R V) ∧
      (Plain (R.D rank) (R.C rank) (probes M R V) ↔ R.Feasible) := by
  obtain ⟨V,h,d⟩ := (distinct_threshold M.base R k nd).mpr room
  exact ⟨V,h,probes_independent M R V,distinct_iff M d⟩

end JCA.BitPins

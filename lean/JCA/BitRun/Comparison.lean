import JCA.Unary.Links
import JCA.DAG.EqualityRun

namespace JCA.BitRun
open DAG Unary Unary.CNF Unary.Guarded Words.ThreeSAT
variable {A X B : Type}

def wireWeight : Wire A X → Nat
  | .fixed _ | .input .. => 1
  | .out _ t _ | .carry _ t _ | .prop _ t _ | .gen _ t _ | .relay _ t _ => t.length + 1

def weight : Node A X B → Nat
  | .arith w => wireWeight w
  | .flag _ => 1
  | .suffix c => c.length + 1

theorem wire_pos (x : Wire A X) : 0 < wireWeight x := by
  cases x <;> exact Nat.succ_pos _

theorem positive (x : Node A X B) : 0 < weight x := by
  cases x with
  | arith w => exact wire_pos w
  | _ => exact Nat.succ_pos _

/-- One tag comparison can discard a mismatched pair of constructors.
    Equal constructors require comparing their payloads. -/
@[inline] private def different {V : Type} [DecidableEq V] {x y : V} {n : Nat}
    (ne : x ≠ y) (pos : 0 < n) : DAG.Run (decide (x = y)) n :=
  (Run.unit false).change (by simp [ne]) |>.weaken pos

variable [DecidableEq A] [DecidableEq X] [DecidableEq B]

/-- Compare the head symbol, the whole word suffix and the bit index.
    Run.same compares each pair of symbols by an atomic sum test. -/
def wireEq (x y : Wire A X) : DAG.Run (decide (x = y)) (12 * wireWeight x) := by
  cases x <;> cases y
  all_goals try exact different (by intro h; contradiction) (Nat.mul_pos (by decide) (wire_pos _))
  · rename_i a b
    exact (Run.unit (decide (a = b))).visit.change
      (by apply Bool.eq_iff_iff.mpr; simp) |>.weaken (by simp [wireWeight,weight])
  · rename_i a i b j
    exact ((Run.unit (decide (a = b))).conj (Run.unit (decide (i = j)))).visit.change
      (by apply Bool.eq_iff_iff.mpr; simp) |>.weaken (by simp [wireWeight])
  all_goals
    rename_i a t i b u j
    exact ((Run.unit (decide (a = b))).conj
      ((Run.same t u).conj (Run.unit (decide (i = j))))).visit.change
        (by apply Bool.eq_iff_iff.mpr; simp) |>.weaken
          (by simp only [wireWeight,probeCost,scanCost]; omega)

def nodeEq (x y : Node A X B) : DAG.Run (x == y) (16 * weight x) := by
  suffices DAG.Run (decide (x = y)) (16 * weight x) from
    this.change (by apply Bool.eq_iff_iff.mpr; simp)
  cases x <;> cases y
  all_goals try exact different (by intro h; contradiction) (Nat.mul_pos (by decide) (positive _))
  · rename_i a b
    exact (wireEq a b).visit.change
      (by apply Bool.eq_iff_iff.mpr; simp) |>.weaken (by have := wire_pos a; rw [weight]; omega)
  · rename_i a b
    exact (Run.unit (decide (a = b))).visit.change
      (by apply Bool.eq_iff_iff.mpr; simp) |>.weaken (by simp [wireWeight,weight])
  · rename_i c d
    exact (Run.same c d).visit.change
      (by apply Bool.eq_iff_iff.mpr; simp) |>.weaken
        (by simp only [weight,probeCost,scanCost]; omega)

end JCA.BitRun

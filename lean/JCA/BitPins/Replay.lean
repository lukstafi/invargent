import JCA.BitPins.Controls
import JCA.BitPins.Bounds

namespace JCA.BitPins.Controls
open Emit
open Partition.Controls (yes no inputs_valid split_yes unsplit)

def good := run 2 15 [4,5,6,4,5,6]
def bad := run 2 15 [4,4,4,6,6,6]

theorem generated (k : Nat) : Yes (marks k) good.result ∧ ¬ Yes (marks k) bad.result := by
  have pos := (measured inputs_valid.1 (marks k)).2.1
  have neg := (measured inputs_valid.2 (marks k)).2.1
  have left : weights yes = [4,5,6,4,5,6] := by decide
  have right : weights no = [4,4,4,6,6,6] := by decide
  rw [left] at pos
  rw [right] at neg
  exact ⟨pos.mpr (inputs_valid.1.iff_feasible.mpr ⟨_,split_yes⟩),
    fun h => unsplit (inputs_valid.2.iff_feasible.mp (neg.mp h))⟩

def stats (m B : Nat) (ws : List Nat) :=
  let r := run m B ws
  (r.result.width,r.result.premise.length,r.result.conclusion.length,r.result.rows.length,
    cells r.result,r.ticks)

example : stats 0 15 [] = (0,0,0,1,1,23) := by decide +kernel
example : stats 1 3 [1,1,1] = (10,3,3,4,72,545) := by decide +kernel
example : stats 2 15 [4,5,6,4,5,6] = (68,30,30,7,731,5819) := by decide +kernel
example : stats 2 15 [4,4,4,6,6,6] = (68,30,30,7,731,5819) := by decide +kernel
example : good.result ≠ bad.result := by decide +kernel

end JCA.BitPins.Controls

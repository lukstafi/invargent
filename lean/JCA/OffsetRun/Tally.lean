import JCA.OffsetRun.GateSize

namespace JCA.OffsetRun
open Offsets

/-- Tail-recursive sum of a rectangular grid. The accumulator stores
    one natural number regardless of how many cells have been seen. -/
private def addAll {k : Nat} (f : Fin k → Nat) : (j : Nat) → j ≤ k → Nat → Nat
  | 0, _, t => t
  | j+1, h, t => addAll f j (Nat.le_of_succ_le h) (t + f ⟨j,h⟩)

private theorem addAll_eq {k : Nat} (f : Fin k → Nat) (j : Nat) (h : j ≤ k) (t : Nat) :
    addAll f j h t = t + ((LowerRun.descend k j h).map f).sum := by
  induction j generalizing t with
  | zero => simp [addAll,LowerRun.descend]
  | succ j ih =>
    rw [addAll,ih,LowerRun.descend,List.map_cons,List.sum_cons,Nat.add_assoc]

def tally {n : Nat} (w : Labels n) :=
  addAll (fun i => addAll (w i) (count n) (Nat.le_refl _) 0) n (Nat.le_refl _) 0

theorem tally_eq {n : Nat} (w : Labels n) : tally w = labelSum w := by
  have eq (is : List (Fin n)) :
      (is.map fun i => ((LowerRun.indices (count n)).map (w i)).sum).sum =
      (is.flatMap fun i => (LowerRun.indices (count n)).map (w i)).sum := by
    induction is <;> simp [*,join_sum]
  simp only [tally,addAll_eq,Nat.zero_add]
  exact eq _

def measure {n : Nat} (w : Labels n) := 2*width n + 2 + 12*span n + 2*tally w + 3*n

theorem measure_eq {n : Nat} (w : Labels n) : measure w = footprint w := by
  rw [measure,tally_eq]
  rfl

end JCA.OffsetRun

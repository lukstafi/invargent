import JCA.OffsetRun.Lower

namespace JCA.OffsetRun
open Offsets
open GroupRun.Loop (iterate run_min mapOnto flatOnto)
variable {S X : Type} {rank : S → Nat} {n d : Nat}

private theorem sum_cost (c : Fin n → Nat) :
    iterate (fun i t => c i + t) 0 n (Nat.le_refl _) = ((LowerRun.indices n).map c).sum := by
  suffices ∀ k h, iterate (fun i t => c i + t) 0 k h =
      ((LowerRun.descend n k h).map c).sum from this n _
  intro k
  induction k <;> simp [iterate,LowerRun.descend, *]

private theorem map_cost (f : Fin n → X) (meter : ∀ i, DAG.Run (f i) d) (t : List X)
    (c : Fin n → Nat) (le : ∀ i, c i ≤ (meter i).ticks) :
    ((LowerRun.indices n).map c).sum ≤ (mapOnto f meter t).ticks := by
  apply Nat.le_trans (Nat.le_of_eq (sum_cost c).symm)
  exact run_min (fun i xs => f i :: xs) t
    (fun i xs => LowerRun.Meter.step (meter i) (· :: xs) 1) c
    (fun i _ => Nat.le_trans (le i) (Nat.le_add_right _ (1+4)))

private theorem flat_cost (f : Fin n → List X) (meter : ∀ i t, DAG.Run (f i ++ t) d) (t : List X)
    (c : Fin n → Nat) (le : ∀ i xs, c i ≤ (meter i xs).ticks) :
    ((LowerRun.indices n).map c).sum ≤ (flatOnto f meter t).ticks := by
  apply Nat.le_trans (Nat.le_of_eq (sum_cost c).symm)
  exact run_min (fun i xs => f i ++ xs) t meter c
    (fun i xs => Nat.le_add_right_of_le (le i xs))

variable (s : Words.Signature rank)

theorem power_min (k : Nat) (p : Pattern rank X) : 6*k ≤ (powerRun s k p).ticks := by
  have e : ∀ j h, iterate (n := k) (fun _ t => 6+t) 0 j h = 6*j := by
    intro j
    induction j <;> simp [iterate, *,Nat.mul_succ,Nat.add_comm 6 (6*_)]
  apply Nat.le_trans (Nat.le_of_eq (e k (Nat.le_refl _)).symm)
  exact run_min (n := k) (fun _ => Words.step s.g) p (d := 2)
    (fun _ q => ⟨Words.step s.g q,2,rfl,Nat.le_refl _⟩) (fun _ => 6) (fun _ _ => Nat.le_refl _)

private theorem grid_cost (n : Nat) :
    ((LowerRun.indices n).map fun i =>
      ((LowerRun.indices (count n)).map fun j => 6*tag i j).sum).sum = 6*tagSum (span n) := by
  rw [← grid_sum]
  have column (i : Fin n) (js : List (Port n)) :
      (js.map fun j => 6*tag i j).sum = 6*(js.map (tag i)).sum := by
    induction js <;> simp [*, Nat.mul_add]
  simp only [grid,column]
  generalize LowerRun.indices n = is
  induction is <;> simp [*, join_sum, column, Nat.mul_add]

theorem grid_min (l : Layer) (test : l = .up ∨ l = .down) (n : Nat) (tail : Row rank n) :
    6*tagSum (span n) ≤ (gridRun s l n tail).ticks := by
  let f := fun i : Fin n => fun j : Port n => number (cell s l i j)
  have le (i : Fin n) (j : Port n) : 6*tag i j ≤ (cellRun s l i j).ticks := by
    rcases test with rfl|rfl
    · exact Nat.le_add_right_of_le (power_min s _ (var (.h i)))
    · exact Nat.le_add_right_of_le (power_min s _ (var (.y i)))
  apply Nat.le_trans (Nat.le_of_eq (grid_cost n).symm)
  exact Nat.le_add_right_of_le (flat_cost (fun i => (LowerRun.indices (count n)).map (f i))
    (fun i t => mapOnto (f i) (cellRun s l i) t) tail _
    (fun i t => map_cost (f i) (cellRun s l i) t _ (le i)))

end JCA.OffsetRun

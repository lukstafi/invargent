import JCA.OffsetRun.Lengths

namespace JCA.OffsetRun
open Offsets

/-- The sum of the first t tags, keeping the radix fixed. -/
def partialSum (v : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => partialSum v t + (mark v t + 1)

/-- Sum the first and second moments simultaneously. Moving the
    negative terms to the left avoids truncated subtraction. -/
theorem moments (v t : Nat) :
    6*partialSum v t + 3*t*radix v + 3*t*t =
      3*t*t*radix v + 2*t*t*t + 7*t := by
  induction t with
  | zero => simp [partialSum]
  | succ t ih =>
    rw [partialSum,mark]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc] at ih ⊢
    omega

/-- A constant number of scalar operations computes the total
    length of all the powers in one tagged layer. -/
def tagSum (v : Nat) := (3*v*v*radix v + 2*v*v*v + 7*v - (3*v*radix v + 3*v*v)) / 6

theorem tag_sum (v : Nat) : tagSum v = partialSum v v := by
  unfold tagSum
  have := moments v v
  omega

private theorem ports (n b t : Nat) (h : t ≤ n) (v : Nat) :
    partialSum v b + ((LowerRun.descend n t h).map
      (fun j => mark v (b+j.val) + 1)).sum = partialSum v (b+t) := by
  induction t with
  | zero => simp [LowerRun.descend,partialSum]
  | succ t ih =>
    rw [Nat.add_succ b t,partialSum,LowerRun.descend,List.map_cons,List.sum_cons]
    rw [← ih (Nat.le_of_succ_le h),Nat.add_assoc (partialSum v b),
      Nat.add_comm (mark v (b + t) + 1)]

theorem join_sum (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append,List.sum_cons,ih,Nat.add_assoc]

theorem grid_sum (n : Nat) : (grid (n := n) tag).sum = tagSum (span n) := by
  rw [tag_sum]
  suffices ∀ k h, ((LowerRun.descend n k h).flatMap
      fun i => (LowerRun.indices (count n)).map (tag i)).sum =
      partialSum (span n) (k*count n) from this n _
  intro k
  induction k with
  | zero => intro; simp [LowerRun.descend,partialSum]
  | succ k ih =>
    intro h
    rw [LowerRun.descend,List.flatMap_cons,join_sum,ih,Nat.succ_mul,Nat.add_comm]
    exact ports _ _ _ (Nat.le_refl _) _

end JCA.OffsetRun

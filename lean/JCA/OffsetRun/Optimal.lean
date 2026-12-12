import JCA.OffsetRun.Pairs
import JCA.OffsetRun.Common

namespace JCA.OffsetRun.Packing
open Offsets Counting
variable {n : Nat} (w : Labels n)

private theorem cross (i : Fin n) (xs ys : List (Fin n)) :
    (xs.flatMap fun a => ys.map (gap w i a)).sum ≤
      ys.length * (xs.map fun a => w i (left a)).sum +
      xs.length * (ys.map fun b => w i (right b)).sum := by
  have step (a : Fin n) :
      (ys.map (gap w i a)).sum ≤ ys.length * w i (left a) + (ys.map fun b => w i (right b)).sum := by
    induction ys with
    | nil => simp
    | cons b ys ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]
      unfold gap at *
      omega
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons,join_sum,List.length_cons,Nat.succ_mul xs.length,
      List.map_cons,List.sum_cons,Nat.mul_add]
    have := step a
    omega

def amount (i : Fin n) := ((LowerRun.indices (count n)).map (w i)).sum

theorem row_sum (i : Fin n) : (row w i).sum ≤ n * amount w i := by
  have h := cross w i (range n) (range n)
  have len : (range n).length = n := List.length_ofFn
  rw [len,← Nat.mul_add] at h
  have le := weight_sub (w i) (port_list n)
    (ys := LowerRun.indices (count n)) (fun _ _ => LowerRun.covered _)
  simp only [List.map_append,join_sum,List.map_map,Function.comp_def] at le
  exact Nat.le_trans h (Nat.mul_le_mul_left n le)

theorem cost : (gaps w).sum ≤ n*labelSum w := by
  have single (is : List (Fin n)) : (is.flatMap (row w)).sum ≤ n*(is.map (amount w)).sum := by
    induction is with
    | nil => simp
    | cons i is ih =>
      rw [List.flatMap_cons,join_sum,List.map_cons,List.sum_cons,Nat.mul_add]
      exact Nat.add_le_add (row_sum w i) ih
  have all (is : List (Fin n)) :
      (is.map (amount w)).sum = (is.flatMap fun i => (LowerRun.indices (count n)).map (w i)).sum := by
    induction is with
    | nil => rfl
    | cons i is ih => rw [List.flatMap_cons,join_sum,List.map_cons,List.sum_cons,ih]; rfl
  refine Nat.le_trans (single _) (Nat.mul_le_mul_left _ ?_)
  have le := weight_sub (amount w) (distinct n) (ys := LowerRun.indices n)
    (fun _ _ => LowerRun.covered _)
  rw [all (LowerRun.indices n)] at le
  exact le

end JCA.OffsetRun.Packing

namespace JCA.OffsetRun
open Offsets Packing

/-- Even counting only the cross pairs in each group forces a fifth
    degree total. This applies to every family satisfying Fresh. -/
theorem optimal {n : Nat} {w : Labels n} (fresh : Offsets.Fresh w) :
    n^5 + n^2 ≤ 2*labelSum w := by
  by_cases pos : 0 < n
  · have h := Counting.triangular (gaps w) (gaps_distinct w fresh) (gaps_positive w fresh)
    rw [gaps_length] at h
    have le := Nat.le_trans h (Nat.mul_le_mul_left _ (cost w))
    rw [Nat.mul_left_comm 2 n, Nat.mul_add,← Nat.pow_add,Nat.mul_one,
      show 3+3 = 1+5 from rfl,Nat.pow_add n 1 5,Nat.pow_one] at le
    conv at le => lhs; rhs; rw [show 3 = 1+2 from rfl,Nat.pow_add,Nat.pow_one]
    rw [← Nat.mul_add] at le
    exact Nat.le_of_mul_le_mul_left le pos
  · obtain rfl : n = 0 := by omega
    simp

end JCA.OffsetRun

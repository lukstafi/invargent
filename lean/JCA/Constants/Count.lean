import JCA.Constants.Enumerate
import JCA.Colouring.Size

namespace JCA.Constants
open Pattern Colouring

variable {X S : Type} {rank : S → Nat} {n : Nat}

theorem count_tuples (choices : Fin n → List X) :
    (Decision.tuples n choices).length =
      (List.ofFn fun i => (choices i).length).foldr (· * ·) 1 := by
  induction n with
  | zero => simp [Decision.tuples]
  | succ n ih =>
    rw [Decision.tuples,List.length_flatMap,List.ofFn_succ,List.foldr_cons]
    let tail := fun i : Fin n => choices i.succ
    rw [sum_of_map _ _ (Decision.tuples n tail).length (fun _ => List.length_map _), ih]

variable (only : ∀ s, rank s = 0) (letters : List S)
    (U : Fin n → Prop) [DecidablePred U]

theorem num_choices (i : Fin n) :
    (choices only letters U i).length = if U i then 1 else i.val + 1 + letters.length := by
  rw [choices]
  split <;> simp [origins] <;> omega

theorem raw_count :
    (Decision.tuples n (choices only letters U)).length =
      ((indices n).map fun i => if U i then 1 else i.val + 1 + letters.length).foldr (· * ·) 1 := by
  rw [count_tuples]
  congr 1
  apply List.ext_getElem <;> simp [num_choices,indices]

theorem pool_bound : (pool only letters U).length ≤
    (n + letters.length) ^ ((indices n).filter fun i => decide (¬ U i)).length := by
  unfold pool
  apply Nat.le_trans (List.length_filter_le _ _)
  rw [raw_count]
  generalize indices n = xs
  induction xs with
  | nil => simp
  | cons i xs ih =>
    by_cases h : U i
    · simpa [h] using ih
    · simp only [List.map_cons,List.foldr_cons,if_neg h,List.filter_cons,
        decide_eq_true (show ¬ U i from h),if_true,List.length_cons,Nat.pow_succ]
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul ih (by omega)

end JCA.Constants

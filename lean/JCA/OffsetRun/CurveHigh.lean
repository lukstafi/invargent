import JCA.OffsetRun.CurveSAT
import JCA.OffsetRun.WorkLower
import JCA.OffsetRun.Pairs

namespace JCA.OffsetRun.Curve
open Offsets Counting Packing
open Words (Signature System)
variable {S A : Type} {rank : S → Nat} {n : Nat} (s : Signature rank)

/-- The upper half of each row already carries n² per port. -/
theorem row_min (w : Labels n) (one : ∀ i x, n*n ≤ w i (right x)) (i : Fin n) :
    n^3 ≤ ((LowerRun.indices (count n)).map (w i)).sum := by
  have le := weight_sub (w i) (map_nodup (distinct n) right_inj)
    (ys := LowerRun.indices (count n)) (fun _ _ => LowerRun.covered _)
  have all (xs : List (Fin n)) : xs.length*(n*n) ≤ ((xs.map right).map (w i)).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.length_cons,Nat.succ_mul,List.map_cons,List.map_cons,List.sum_cons]
      have := one i x
      omega
  have e := Nat.le_trans (all _) le
  rw [range,List.length_ofFn,← Nat.pow_two,← Nat.pow_succ'] at e
  exact e

theorem fourth_min (w : Labels n) (one : ∀ i x, n*n ≤ w i (right x)) :
    n^4 ≤ labelSum w := by
  have bound (xs : List (Fin n)) : xs.length*n^3 ≤
      (xs.flatMap fun i => (LowerRun.indices (count n)).map (w i)).sum := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.length_cons,Nat.succ_mul,List.flatMap_cons,join_sum]
      have := row_min w one i
      omega
  have h := bound (LowerRun.indices n)
  rw [LowerRun.indices_length,← Nat.pow_succ'] at h
  exact h

private theorem peak_right (i x : Fin n) : n*n ≤ grid (Short.modulus n) i (right x) := by
  have h := (Short.valid n).1
  unfold count at h
  have := Nat.mul_le_mul (Nat.le_add_right n x.val) (show n ≤ 2*Short.modulus n by omega)
  simp only [right,grid,mark]
  omega

theorem high (i : Fin n) :
    n^3 ≤ ((LowerRun.indices (count n)).map (grid (Short.modulus n) i)).sum :=
  row_min _ peak_right i

theorem fourth (n : Nat) : n^4 ≤ labelSum (k := n) (plan.key n).value :=
  fourth_min _ peak_right

theorem work_lower (es : System A (Fin n)) : 12*(groups es)^4 ≤ (run s es).ticks := by
  let gs := LowerRun.Meter.normalize 0 es
  let k := LowerRun.Meter.length gs.result
  let f := LowerRun.offset n k.result
  let ls := LowerRun.Meter.map (LowerRun.Meter.gate (f := f) (d := 4)
    (fun x => ⟨f x,4,rfl,Nat.le_refl _⟩)) gs.result
  let p := padRun ls.result
  have eq : n+k.result+1+1+p.result.length = groups es := by
    rw [p.correct,size,ls.correct,List.length_map,k.correct,gs.correct,Words.Normalize.gate_count]
    unfold groups extent
    omega
  have h := build_plan_min s plan p.result
  conv at h => lhs; rw [eq]
  exact Nat.le_trans (Nat.mul_le_mul_left 12 (fourth _))
    (Nat.le_add_right_of_le (Nat.le_trans h (Nat.le_add_left ..)))

end JCA.OffsetRun.Curve

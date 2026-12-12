import JCA.OffsetRun.Forecast

namespace JCA.OffsetRun
open Offsets Words.Normalize
open Words (Signature System Solvable letters)
variable {S A : Type} {rank : S → Nat} {m n : Nat} (s : Signature rank) (mode : Mode)

def frame (mode : Mode) (n : Nat) := footprint (k := n) (mode.key n).value

theorem mode_size (es : System A (Fin m)) (alphabet : List S) :
    (compileMode s mode es).size alphabet =
      alphabet.length + frame mode (extent es) + (letters es + 6*Words.variables es) := by
  let gs := program m (emit 0 es)
  let n := m + (emit 0 es).length + 1 + gs.length
  have e : n = extent es := by
    simp only [n,gs,program,List.length_map,gate_count,extent]
    omega
  rw [← e,← extra_emit 0 es,← extra_program]
  exact build_exactBy s gs (mode.key n).value alphabet

theorem mode_iff [Subsingleton A] (a : A) (mono : Monadic.Mono rank)
    (es : System A (Fin m)) :
    (compileMode s mode es).Yes ↔ Solvable es :=
  (convert_iff s.base (buildBy s (program m (emit 0 es)) (mode.key _).value) rfl).trans
    (reductionBy s mono a es (mode.fresh _))

theorem total_le (w : Labels n) (k : Nat) (h : ∀ i j, w i j ≤ k) :
    labelSum w ≤ span n * k := by
  have cells (i : Fin n) (xs : List (Port n)) : (xs.map (w i)).sum ≤ xs.length*k := by
    induction xs with
    | nil => simp
    | cons j xs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add ih (h i j)
  have rows (is : List (Fin n)) :
      (is.flatMap fun i => (LowerRun.indices (count n)).map (w i)).sum ≤ is.length*(count n*k) := by
    induction is with
    | nil => simp
    | cons i is ih =>
      rw [List.flatMap_cons,join_sum,List.length_cons,Nat.succ_mul,Nat.add_comm]
      refine Nat.add_le_add ih ?_
      simpa using cells i (LowerRun.indices _)
  simpa only [labelSum,grid,LowerRun.indices_length,span,Nat.mul_assoc] using rows (LowerRun.indices n)

def allowance (mode : Mode) (n : Nat) :=
  2*width n + 2 + 12*span n + 2*(span n * mode.limit n) + 9*n

theorem allowed (es : System A (Fin m)) (alphabet : List S) :
    (compileMode s mode es).size alphabet ≤ alphabet.length + allowance mode (extent es) := by
  rw [mode_size]
  have sum := total_le _ _ (mode.le (n := extent es))
  have slots : letters es + Words.variables es ≤ extent es := by
    rw [← length_total]
    unfold extent
    omega
  unfold frame footprint labelSum allowance
  unfold labelSum at sum
  omega

end JCA.OffsetRun

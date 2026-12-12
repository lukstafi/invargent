import JCA.OffsetRun.CurveHigh
import JCA.OffsetRun.CurvePrefix

namespace JCA.OffsetRun.Curve
open Words Monadic
variable {S T I : Type} {rank : S → Nat} {target : T → Nat} {n : Nat} (s : Signature target)

theorem written_lower (cs : ThreeSAT.Formula Nat) (symbols : List T) :
    (124*cs.length+4)^4 ≤ (satExecute s cs).1.size symbols := by
  rw [forecast_run,forecast_eq,← total_eq]
  have := fourth (total cs.length)
  unfold frame footprint
  omega

theorem sat_lower (cs : ThreeSAT.Formula Nat) :
    12*(124*cs.length+4)^4 ≤ (satExecute s cs).2 := by
  let w := BitRun.Word.compile () cs
  have e : groups w.result.2 = 124*cs.length+4 := by rw [w.correct,groups,sat_extent]; exact total_eq _
  have h := work_lower s w.result.2
  conv => lhs; rw [← e]
  unfold satExecute BitRun.record satRun
  dsimp only
  refine Nat.le_trans ?_ (bind_lower w (words s) _)
  exact Nat.le_trans h (weaken_lower (run s w.result.2) _)

private theorem route_min {l k : Nat} {cs : ThreeSAT.Formula Nat}
    (r : DAG.Run cs (BitRun.total l)) (size : cs.length ≤ Direct.satBound 1 * (l+1)^5)
    (le : k ≤ cs.length) (symbols : List T) :
    let out := BitRun.record (route s r size)
    12*(124*k+4)^4 ≤ out.2 ∧ (124*k+4)^4 ≤ out.1.size symbols := by
  have count : k ≤ r.result.length := by rw [r.correct]; exact le
  have pow := Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left 124 count) 4) 4
  have ticks := Nat.le_trans (Nat.mul_le_mul_left 12 pow) (sat_lower s r.result)
  have e : BitRun.record (route s r size) =
      let u := satExecute s r.result
      (u.1,r.ticks+u.2) := rfl
  rw [e]
  exact ⟨Nat.le_trans ticks (Nat.le_add_left ..),
    Nat.le_trans pow (written_lower s r.result symbols)⟩

variable [DecidableEq S] [DecidableEq I] [Subsingleton (Letter rank)]
    (U : Fin n → Prop) [DecidablePred U] (mono : Mono rank)
    (alphabet : List S) (is : List I) (D C : I → Constraint rank (Fin n))

theorem prefix_lower (symbols : List T) :
    let h := 124*(296*(is.length * n^4)) + 4
    let out := prefixExecute s U mono alphabet is D C
    12*h^4 ≤ out.2 ∧ h^4 ≤ out.1.size symbols :=
  route_min s (BitRun.run U mono alphabet is D C) (Direct.sat_size ..)
    (FrontSize.clauses_lower U mono alphabet is D C) symbols

theorem twenty (same : is.length = n) (symbols : List T) :
    let out := prefixExecute s U mono alphabet is D C
    12*n^20 ≤ out.2 ∧ n^20 ≤ out.1.size symbols := by
  have le : n^5 ≤ 124*(296*(is.length * n^4)) + 4 := by
    rw [same,Nat.pow_succ,Nat.mul_comm (n^4)]
    omega
  have pow := Nat.pow_le_pow_left le 4
  rw [← Nat.pow_mul] at pow
  obtain ⟨ticks,size⟩ := prefix_lower s U mono alphabet is D C symbols
  exact ⟨Nat.le_trans (Nat.mul_le_mul_left 12 pow) ticks,Nat.le_trans pow size⟩

end JCA.OffsetRun.Curve

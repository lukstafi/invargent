import JCA.OffsetRun.CoupledSAT
import JCA.OffsetRun.CurveHigh

namespace JCA.OffsetRun.Coupled
open Offsets Packing
open Words (Signature Gate System)
variable {S A : Type} {rank : S → Nat} {n : Nat} (s : Signature rank)

theorem fourth (n : Nat) : n^4 ≤ labelSum (k := n) (plan.key n).value := by
  apply Curve.fourth_min
  intro i x
  have h := (Short.valid n).1
  unfold count at h
  have k := Nat.mul_le_mul (show n ≤ n+x.val+1 by omega)
    (show n ≤ 2*Short.modulus n by omega)
  change n*n ≤ Curve.arc (Short.modulus n) i (right x)
  simp only [right,Curve.arc]
  omega

theorem build_lower (gs : List (Gate A (Fin n))) :
    planTicks plan (n+gs.length) ≤ (buildRun s gs).ticks := by
  let a := LowerRun.Meter.array gs
  have h := render_extra_min s plan a.result (glueRun a.result)
  have e : a.result.size = gs.length := (congrArg Array.size a.correct).trans List.size_toArray
  conv => lhs; rw [← e]
  exact Nat.le_trans h (Nat.le_add_left ..)

theorem work_lower (es : System A (Fin n)) : 12*(extent es)^4 ≤ (run s es).ticks := by
  let gs := LowerRun.Meter.normalize 0 es
  let k := LowerRun.Meter.length gs.result
  let f := LowerRun.offset n k.result
  let ls := LowerRun.Meter.map (LowerRun.Meter.gate (f := f) (d := 4)
    (fun x => ⟨f x,4,rfl,Nat.le_refl _⟩)) gs.result
  have eq : n+k.result+1+ls.result.length = extent es := by
    rw [ls.correct,List.length_map,k.correct,gs.correct,Words.Normalize.gate_count]
    unfold extent
    omega
  have h := build_lower s ls.result
  conv at h => lhs; rw [eq]
  exact Nat.le_trans (Nat.mul_le_mul_left 12 (fourth _))
    (Nat.le_add_right_of_le (Nat.le_trans h (Nat.le_add_left ..)))

end JCA.OffsetRun.Coupled

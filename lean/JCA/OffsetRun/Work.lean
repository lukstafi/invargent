import JCA.OffsetRun.Render
import JCA.OffsetRun.Size

namespace JCA.OffsetRun
open Offsets Words.Normalize
variable {S A : Type} {rank : S → Nat} {m n : Nat} (s : Words.Signature rank)

def budget (n : Nat) := 4*gridCost n + 190*n + 20

theorem budget_mono (h : n ≤ m) : budget n ≤ budget m := by
  have gs : gridCost n ≤ gridCost m :=
    Nat.add_le_add_right (GroupRun.Loop.mono h (GroupRun.Loop.mono (count_mono h)
      (Nat.add_le_add_right (Nat.add_le_add_right (GroupRun.Loop.mono (peak_mono h) (Nat.le_refl _)) _) _))) _
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ gs)
    (Nat.mul_le_mul_left _ h)) _

/-- The exact number of groups accounts for both the suffix indices
    and the tests. Each stage uses the preceding computed result. -/
def run (es : Words.System A (Fin m)) : DAG.Run (compile s es) (budget (extent es)) :=
  let gates := LowerRun.Meter.normalize 0 es
  let k := LowerRun.Meter.length gates.result
  let f := LowerRun.offset m k.result
  let numbered := LowerRun.Meter.map (LowerRun.Meter.gate (f := f) (d := 4)
    (fun x => ⟨f x,4,rfl,Nat.le_refl _⟩)) gates.result
  let out := buildRun s numbered.result
  ⟨out.result,gates.ticks+k.ticks+numbered.ticks+out.ticks+4,
    by
      rw [out.correct,numbered.correct]
      unfold f
      rw [k.correct,gates.correct]
      rfl,
    by
      have a := gates.bound
      have b := k.bound
      have c := numbered.bound
      have d := out.bound
      have g : gates.result.length = symbols es + 3*es.length := by rw [gates.correct,gate_count]
      have e := k.correct
      have l : numbered.result.length = gates.result.length := by rw [numbered.correct,List.length_map]
      have total : m+k.result+1+numbered.result.length = extent es := by unfold extent; omega
      change _ ≤ buildCost (m+k.result+1) numbered.result.length at d
      simp only [buildCost,renderCost,total] at d
      simp only [GroupRun.Loop.budget,LowerRun.Meter.cost,LowerRun.size,budget] at a d ⊢
      omega⟩

open Polynomial in
def workGrowth : Growth budget := by
  change Growth (fun n => budget n)
  simp only [budget,gridCost,layerCost,charge,GroupRun.Loop.budget,peak,mark,radix,span,count]
  repeat' first | exact linear | exact constant _ | apply plus | apply times

set_option maxRecDepth 4096 in
theorem budget_degree (n : Nat) : budget n ≤ budget 1 * (n+1)^8 := workGrowth.le n

end JCA.OffsetRun

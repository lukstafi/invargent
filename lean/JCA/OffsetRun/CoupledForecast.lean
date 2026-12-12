import JCA.OffsetRun.CoupledSAT
import JCA.Words.Controls

namespace JCA.OffsetRun.Coupled.Controls
open Words.Controls

set_option maxRecDepth 4096
set_option maxHeartbeats 500000

theorem one : forecast 1 = 269486204 := by decide +kernel
theorem two : forecast 2 = 4072526092 := by decide +kernel

/-- Both counts refer to the actual numbered compiler, independent of
    which variables or polarities occur in these clauses. -/
theorem sizes (cs : Words.ThreeSAT.Formula Nat) :
    (cs.length = 1 → (satExecute sig cs).1.size [false,true] = 269486206) ∧
    (cs.length = 2 → (satExecute sig cs).1.size [false,true] = 4072526094) := by
  rw [forecast_run]
  exact ⟨fun h => by rw [h,one]; rfl,fun h => by rw [h,two]; rfl⟩

end JCA.OffsetRun.Coupled.Controls

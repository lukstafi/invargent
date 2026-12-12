import JCA.OffsetRun.WorkLower
import JCA.OffsetRun.Prefix
import JCA.Monadic.Controls

namespace JCA.OffsetRun.Controls
open Words.Controls

def small :=
  let e := satExecute sig []
  (e.1.n,e.1.premise.length,e.1.conclusion.length,e.1.exampleRow.length,
    e.1.size [false,true],e.2)

set_option maxRecDepth 4096 in
theorem empty_run : small = (1,3,3,7,191,1634) := by rfl

theorem tagged_cell :
    (cellRun sig .up (0 : Fin 1) ⟨2,by decide⟩).ticks = 307 := by rfl

theorem three_ports : (gridRun sig .down 1 []).ticks = 590 := by rfl

def unit (b : Bool) : Words.ThreeSAT.Clause Nat := ((0,b),(0,b),(0,b))

theorem accepted : (satExecute sig [unit true]).1.Yes := by
  apply (three_sat sig mono _ [false,true]).2.2.mpr
  exact ⟨fun _ => true,by simp [Words.ThreeSAT.SatAt,Words.ThreeSAT.TrueAt,unit]⟩

theorem rejected : ¬(satExecute sig [unit true,unit false]).1.Yes := by
  intro yes
  obtain ⟨v,h⟩ := (three_sat sig mono _ [false,true]).2.2.mp yes
  cases b : v 0 <;> simp [Words.ThreeSAT.SatAt,Words.ThreeSAT.TrueAt,unit,b] at h

/-- The large rows stay behind a variable until forecast_run has
    replaced them with the scalar expression. -/
theorem sizes (cs : Words.ThreeSAT.Formula Nat) :
    (cs.length = 1 → (satExecute sig cs).1.size [false,true] = 8195413845504653) ∧
    (cs.length = 2 → (satExecute sig cs).1.size [false,true] = 1938008624835180507) := by
  rw [forecast_run]
  constructor <;> intro h <;> rw [h] <;> decide

open Monadic.Controls

/-- The source prefix declares the first variable universal. The
    accepting family has a solution y = g(x) on two disjoint premises. -/
theorem prefix_accept :
    (prefixExecute sig prefixU mono [false,true] [false,true] D C).1.Yes :=
  (prefix_reduction sig prefixU mono [false,true] [false,true] D C
    alphabet listedAll listedAll mono [false,true]).2.2.mpr ⟨Fin 2,expected,Monadic.Controls.accepted⟩

theorem prefix_reject :
    ¬(prefixExecute sig prefixU mono [false,true] [false,true] D bad).1.Yes :=
  mt (prefix_reduction sig prefixU mono [false,true] [false,true] D bad
    alphabet listedAll listedAll mono [false,true]).2.2.mp Monadic.Controls.rejected

end JCA.OffsetRun.Controls

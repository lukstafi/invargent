import JCA.OffsetRun.Controls
import JCA.OffsetRun.CurveLower
import JCA.OffsetRun.Families

namespace JCA.OffsetRun.Curve.Controls
open Words.Controls
open OffsetRun.Controls (unit)

theorem labels :
    (List.finRange 9).map (grid (Short.modulus 4) (1 : Fin 4)) =
      [1,25,53,74,99,117,139,165,184] := by rfl

theorem repeated :
    (List.finRange 9).map (grid (Short.modulus 4) (0 : Fin 4)) =
    (List.finRange 9).map (grid (Short.modulus 4) (3 : Fin 4)) := by rfl

def small :=
  let e := satExecute sig []
  (e.1.n,e.1.premise.length,e.1.conclusion.length,e.1.exampleRow.length,
    e.1.size [false,true],e.2)

set_option maxRecDepth 4096 in
theorem empty_run : small = (4,36,38,78,7382,48928) := by rfl

theorem accepted : (satExecute sig [unit true]).1.Yes := by
  apply (three_sat sig mono _ [false,true]).2.2.mpr
  exact ⟨fun _ => true,by simp [Words.ThreeSAT.SatAt,Words.ThreeSAT.TrueAt,unit]⟩

theorem rejected : ¬(satExecute sig [unit true,unit false]).1.Yes := by
  intro yes
  obtain ⟨v,h⟩ := (three_sat sig mono _ [false,true]).2.2.mp yes
  cases b : v 0 <;> simp [Words.ThreeSAT.SatAt,Words.ThreeSAT.TrueAt,unit,b] at h

open Monadic.Controls

theorem prefix_accept :
    (prefixExecute sig prefixU mono [false,true] [false,true] D C).1.Yes :=
  (prefix_reduction sig prefixU mono [false,true] [false,true] D C
    alphabet listedAll listedAll mono [false,true]).2.2.mpr ⟨Fin 2,expected,Monadic.Controls.accepted⟩

theorem prefix_reject :
    ¬(prefixExecute sig prefixU mono [false,true] [false,true] D bad).1.Yes :=
  mt (prefix_reduction sig prefixU mono [false,true] [false,true] D bad
    alphabet listedAll listedAll mono [false,true]).2.2.mp Monadic.Controls.rejected

end JCA.OffsetRun.Curve.Controls

namespace JCA.OffsetRun.Curve.Families
open Words.Controls Monadic OffsetRun.Families

def output (n : Nat) (ok : Bool) :=
  prefixExecute sig (fun _ => False) mono [false,true] (names n) D (C ok)

/-- For both truth values the source grows linearly and both costs grow
    to at least the twentieth power of the number of coordinates. -/
theorem large (n : Nat) (ok : Bool) :
    let k := n+1
    let out := output k ok
    OffsetRun.Families.input k ok ≤ 7*k+2 ∧
    12*k^20 ≤ out.2 ∧ k^20 ≤ out.1.size [false,true] ∧ (out.1.Yes ↔ ok = true) := by
  intro k
  have yes := (plain_reduction sig mono [false,true] (names k) D (C ok)
    Monadic.Controls.alphabet Monadic.Controls.listedAll named mono [false,true]).2.2
  have h := twenty sig (fun _ => False) mono [false,true] (names k) D (C ok)
    List.length_ofFn [false,true]
  refine ⟨?_,h.1,h.2,yes.trans (answer n ok)⟩
  rw [OffsetRun.Families.scale]
  cases ok <;> simp <;> omega

end JCA.OffsetRun.Curve.Families

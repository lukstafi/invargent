import JCA.OffsetRun.Controls
import JCA.OffsetRun.ShortLower
import JCA.OffsetRun.Families

namespace JCA.OffsetRun.Short.Controls
open Words.Controls
open OffsetRun.Controls (unit)

theorem labels :
    (List.finRange 3).map (label (modulus 1) (0 : Fin 1)) = [1,52,105] := by rfl

set_option maxRecDepth 4096 in
theorem search :
    ((Primes.search 127).result,(Primes.search 127).ticks) = (131,1744) := by rfl

def small :=
  let e := satExecute sig []
  (e.1.n,e.1.premise.length,e.1.conclusion.length,e.1.exampleRow.length,
    e.1.size [false,true],e.2)

set_option maxRecDepth 4096 in
theorem empty_run : small = (1,3,3,7,377,2792) := by rfl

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

end JCA.OffsetRun.Short.Controls

namespace JCA.OffsetRun.Short.Families
open Words.Controls Monadic OffsetRun.Families

def output (n : Nat) (ok : Bool) :=
  prefixExecute sig (fun _ => False) mono [false,true] (names n) D (C ok)

/-- For both truth values the source grows linearly and both costs grow
    to at least the twenty-fifth power of the number of coordinates. -/
theorem large (n : Nat) (ok : Bool) :
    let k := n+1
    let out := output k ok
    OffsetRun.Families.input k ok ≤ 7*k+2 ∧
    6*k^25 ≤ out.2 ∧ k^25 ≤ out.1.size [false,true] ∧ (out.1.Yes ↔ ok = true) := by
  intro k
  have yes := (plain_reduction sig mono [false,true] (names k) D (C ok)
    Monadic.Controls.alphabet Monadic.Controls.listedAll named mono [false,true]).2.2
  have h := twenty_five sig (fun _ => False) mono [false,true] (names k) D (C ok)
    List.length_ofFn [false,true]
  refine ⟨?_,h.1,h.2,yes.trans (answer n ok)⟩
  rw [OffsetRun.Families.scale]
  cases ok <;> simp <;> omega

end JCA.OffsetRun.Short.Families

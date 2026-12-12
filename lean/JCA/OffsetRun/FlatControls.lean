import JCA.OffsetRun.CoupledFlat
import JCA.Words.Controls

namespace JCA.OffsetRun.Coupled.Controls
open Words.Controls

def unfolded :=
  let e := flatSAT sig mono []
  (e.1.n,e.1.premise.length,e.1.conclusion.length,e.1.exampleRow.length,
    e.1.size [false,true],e.2)

set_option maxRecDepth 4096 in
theorem written : unfolded = (1,3,3,8,202,3217) := by decide +kernel

end JCA.OffsetRun.Coupled.Controls

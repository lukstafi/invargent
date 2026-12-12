import JCA.RationalWire.Fixed
import JCA.RationalTransfer.Collapse
import JCA.Chains.Controls

namespace JCA.RationalWire
open RationalTrees RationalReplay
variable {X Q Y : Type}

open Chains.Controls

theorem rejected : ¬ (compact (conflict false)).Yes := by
  rw [reduction_fixed,← (conflict false).binary false]
  exact Chains.Controls.rejected

theorem accepted : (compact (conflict true)).Yes := by
  rw [reduction_fixed,← (conflict true).binary false]
  exact Chains.Controls.accepted

/-- The unguarded binary output accepts an unsatisfiable source.
    Monitoring rules out every rational answer to the same source. -/
theorem separation :
    RationalTransfer.Collapse.HasRationalAnswer (conflict false).compile ∧
    ¬ (target (conflict false)).Yes := by
  refine ⟨RationalTransfer.Collapse.collapse _,?_⟩
  rw [reduction_sreu,← reduction_fixed]
  exact rejected

end JCA.RationalWire

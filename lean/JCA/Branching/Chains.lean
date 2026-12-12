import JCA.Branching.Reduction
import JCA.Chains.Reduction

namespace JCA.Branching.Padding

variable {S I C X : Type} {r : S → Nat}
  [DecidableEq I] [DecidableEq C] (P : Padding r) (R : Chains.System I C X)

/-- From an arbitrary finite system of rigid equations over one binary
    constructor and constants, including the empty system, to two JCA
    implications over any signature with a constant and a branching symbol. -/
theorem chains :
    HasAnswer (P.rows R.compile.D) (P.rows R.compile.C) ↔ ∃ d, R.Solves d :=
  (P.reflect_iff R.compile R.compile.C).trans R.reduction

theorem shape (row : Bool) :
    (P.rows R.compile.D row).length = 1 ∧ (P.rows R.compile.C row).length = 1 :=
  P.one_equation R.compile row

end JCA.Branching.Padding

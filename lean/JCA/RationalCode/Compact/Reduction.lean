import JCA.RationalCode.Compact.Compiler
import JCA.RationalWire.Final

namespace JCA.RationalCode.Compact
open Binary Binary.Problem

section
variable {G I H : Type} {L : Layout (G ⊕ I)} {R : Problem L H}
    [DecidableEq I] [DecidableEq H] (E : R.Index)

def guarded := plain E.coords E.slots (RationalTransfer.pin E) (RationalTransfer.conclusion E)

theorem guarded_iff (base : Ground L) : (guarded E).Yes ↔ HasAnswer E.D E.C :=
  (plain_iff _ _ _ _ (RationalWire.admissible E)).trans
    (RationalWire.finite_iff E base (RationalWire.detects _) (RationalWire.supplies _))

end

variable {I C X : Type} [DecidableEq I] [DecidableEq C] [DecidableEq X]
    (M : Chains.System I C X)

def target := guarded M.compile

/-- Reduce ground simultaneous rigid E-unification to two implications
    over rational trees with one constant and two binary symbols. Each
    premise and conclusion is a single equation. -/
theorem reduction_sreu : (target M).Yes ↔ ∃ env, M.Solves env :=
  (guarded_iff M.compile (Chains.atom none M.base)).trans M.reduction

end JCA.RationalCode.Compact

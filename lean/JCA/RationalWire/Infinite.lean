import JCA.RationalWire.Fixed
import JCA.Infinite.Transfer

namespace JCA.RationalWire
open RationalTrees RationalReplay
variable {X Q Y : Type}

variable {S : Type} {rank : S → Nat}

def Plain.Unrestricted (P : Plain rank X) :=
  Infinite.HasAnswer (fun b => [P.D b]) (fun b => [P.C b])

theorem Plain.same (P : Plain rank X) : P.Unrestricted ↔ P.Yes :=
  Infinite.hasAnswer_iff _ _

variable {I C : Type} [DecidableEq I] [DecidableEq C] (M : Chains.System I C X)

/-- The same four equations work when infinitely many distinct
    subtrees are allowed. Answers are still finite systems. -/
theorem unrestricted : (target M).Unrestricted ↔ ∃ env, M.Solves env :=
  (target M).same.trans (reduction_sreu M)

theorem unrestricted_fixed [DecidableEq X] :
    (compact M).Unrestricted ↔ ∃ env, M.Solves env :=
  (compact M).same.trans (reduction_fixed M)

end JCA.RationalWire

import JCA.Flow.One
import JCA.CMLog

namespace JCA.Flow
open Chains TwoRigid
variable {C S : Type} (D : Spec C S)

namespace CM
open Repeated.CM2 FixedAlias

/-- Both the program and the initial configuration go into the
    same ground argument. The interpreter supplies all other rules. -/
def word (p : Code) (v : Point) := input CMLog.D CMLog.finish (CMLog.start p v)
def fixed := body CMLog.D CMLog.finish

theorem injective {p q : Code} {v w : Point} (e : word p v = word q w) : p = q ∧ v = w :=
  CMLog.start_inj (input_inj CMLog.D CMLog.finish e)

theorem halting (p : Code) (v : Point) :
    Ask ((G,word p v) :: fixed) ↔ Terminates p v :=
  (Flow.ask_iff CMLog.D CMLog.finish (CMLog.start p v)).trans (CMLog.reduction p v)

def H := table (spec CMLog.D CMLog.finish)
def k := code (spec CMLog.D CMLog.finish) (header CMLog.D CMLog.finish)

/-- Alternatively fix both congruences and put the one varying
    subtree in the second goal. -/
theorem query (p : Code) (v : Point) :
    TinyRigid.Query H k (word p v) ↔ Terminates p v :=
  (Flow.query_iff CMLog.D CMLog.finish (CMLog.start p v)).trans (CMLog.reduction p v)

end CM

end JCA.Flow

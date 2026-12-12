import JCA.Counter.Reduction
import JCA.RationalWire.Infinite

namespace JCA.Counter
variable {S : Type}

variable [DecidableEq S] (M : List (Edge S)) (ss : Binary.Cover S) (x z : Config S)

/-- Exactly two plain implications, each side a single equation,
    over one binary symbol and one constant. -/
theorem finite :
    HasAnswer (rigid M ss x z).compile.D (rigid M ss x z).compile.C ↔ Run M x z :=
  (rigid M ss x z).reduction.trans (reduction M ss x z)

theorem rational :
    (RationalWire.compact (rigid M ss x z)).Yes ↔ Run M x z :=
  (RationalWire.reduction_fixed _).trans (reduction M ss x z)

theorem infinite :
    (RationalWire.compact (rigid M ss x z)).Unrestricted ↔ Run M x z :=
  (RationalWire.unrestricted_fixed _).trans (reduction M ss x z)

end JCA.Counter

import JCA.Counter.Rows
import JCA.RationalWire.Search

namespace JCA.Counter
variable {S : Type}

open RationalWire

variable [DecidableEq S] (M : List (Edge S)) (ss : Binary.Cover S) (x z : Config S)

def question := smallest (rigid M ss x z)

theorem rational_binary_iff : (question M ss x z).Yes ↔ Run M x z :=
  (rational_binary _).trans (reduction M ss x z)

theorem infinite_binary_iff : (question M ss x z).Unrestricted ↔ Run M x z :=
  (infinite_binary _).trans (reduction M ss x z)

theorem search : (∃ n, (find (rigid M ss x z) n).isSome = true) ↔ Run M x z :=
  (search_iff _).trans (reduction M ss x z)

/-- Exhaustive search on the same binary question is complete for
    arbitrary infinite trees, including nonregular valuations. -/
theorem search_complete :
    (∃ n, (find (rigid M ss x z) n).isSome = true) ↔ (question M ss x z).Unrestricted :=
  (search ..).trans (infinite_binary_iff ..).symm

end JCA.Counter

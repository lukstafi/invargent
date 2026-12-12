import JCA.Halting.Rigid
import JCA.RationalWire.Search
import JCA.BinaryCode.Branching

namespace JCA.Halting
open Turing
variable {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : Machine Q A) (qs : Binary.Cover Q) (as : Binary.Cover A)

/-- Over finite trees and the smallest branching alphabet, the
    original two implications of the finite proof suffice. -/
theorem finite (w : List A) :
    HasAnswer (instanceOf M qs as w).compile.D (instanceOf M qs as w).compile.C ↔ M.Halts w :=
  (instanceOf M qs as w).reduction.trans (rigid_iff M qs as w)

/-- The monitored question uses the same alphabet. It is shared
    by the rational and arbitrary infinite tree semantics. -/
def question (w : List A) := RationalWire.smallest (instanceOf M qs as w)

theorem rational (w : List A) : (question M qs as w).Yes ↔ M.Halts w :=
  (RationalWire.rational_binary _).trans (rigid_iff M qs as w)

theorem infinite (w : List A) : (question M qs as w).Unrestricted ↔ M.Halts w :=
  (RationalWire.infinite_binary _).trans (rigid_iff M qs as w)

theorem search (w : List A) :
    (∃ n, (RationalWire.find (instanceOf M qs as w) n).isSome = true) ↔ M.Halts w :=
  (RationalWire.search_iff _).trans (rigid_iff M qs as w)

variable {S : Type} {r : S → Nat} (L : BinaryCode.Branching r)

theorem branching (w : List A) :
    (L.source (instanceOf M qs as w)).Yes ↔ M.Halts w :=
  (L.rational _).trans (rigid_iff M qs as w)

theorem unrestricted (w : List A) :
    (L.source (instanceOf M qs as w)).Unrestricted ↔ M.Halts w :=
  (L.unrestricted _).trans (rigid_iff M qs as w)

end JCA.Halting

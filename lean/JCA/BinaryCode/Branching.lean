import JCA.BinaryCode.Wide.Correct
import JCA.RationalWire.Minimal

namespace JCA.BinaryCode.Branching
open RationalWire

variable {S I C X Q : Type} {r : S → Nat} (L : Branching r)
    [DecidableEq X] (xs : Binary.Cover X) (qs : Binary.Cover Q)
    (p : Bool → PinsFor X Q) (D : Bool → System X (Q ⊕ X))

def compile :=
  L.plain (roster xs qs).items
    ((scheme xs).side (side p false) (side p true))
    ((scheme xs).side (side p true) (side p false))
    ((scheme xs).out (side p false) (output xs false (D false)))
    ((scheme xs).out (side p true) (output xs true (D true)))

theorem compile_iff (ok : Admissible p) :
    (L.compile xs qs p D).Yes ↔ RationalWire.compile xs qs p D :=
  L.convert (scheme xs) (roster xs qs).items (internals xs).items (roster xs qs).complete
    (internals xs).complete (opposite xs ok) (fun v w => separated v w ok)

variable [DecidableEq I] [DecidableEq C] (M : Chains.System I C X)

/-- The output has two implications with one equation on each side.
    Only the chosen constant and the branching symbol occur in its syntax. -/
def source :=
  L.compile M.compile.coords M.compile.slots
    (RationalTransfer.pin M.compile) (RationalTransfer.conclusion M.compile)

theorem rational (L : Branching r) (M : Chains.System I C X) :
    (L.source M).Yes ↔ ∃ env, M.Solves env :=
  (L.compile_iff _ _ _ _ (admissible M.compile)).trans (reduction_lists M)

theorem unrestricted (L : Branching r) (M : Chains.System I C X) :
    (L.source M).Unrestricted ↔ ∃ env, M.Solves env :=
  (L.source M).same.trans (L.rational M)

end JCA.BinaryCode.Branching

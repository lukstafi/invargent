import JCA.RationalWire.Infinite
import JCA.BinaryCode.Apply

namespace JCA.RationalWire
open RationalTrees RationalReplay
variable {X Q Y : Type}

def minimal : Alphabet Binary.Signature.arity := ⟨false,rfl,true,rfl⟩

section
variable [DecidableEq X] (xs : Binary.Cover X) (qs : Binary.Cover Q)
    (p : Bool → PinsFor X Q) (C : Bool → System X (Q ⊕ X))

def single :=
  minimal.plain (roster xs qs).items
    ((BinaryCode.scheme xs).side (side p false) (side p true))
    ((BinaryCode.scheme xs).side (side p true) (side p false))
    ((BinaryCode.scheme xs).out (side p false) (output xs false (C false)))
    ((BinaryCode.scheme xs).out (side p true) (output xs true (C true)))

theorem single_iff (ok : Admissible p) :
    (single xs qs p C).Yes ↔ compile xs qs p C :=
  (minimal.valid ..).trans (BinaryCode.compile_iff xs qs p C ok)

end

variable {I C : Type} [DecidableEq I] [DecidableEq C] [DecidableEq X] (M : Chains.System I C X)

/-- Four ordinary equations over a constant and a binary symbol. -/
def smallest :=
  single M.compile.coords M.compile.slots
    (RationalTransfer.pin M.compile) (RationalTransfer.conclusion M.compile)

theorem rational_binary : (smallest M).Yes ↔ ∃ env, M.Solves env :=
  (single_iff _ _ _ _ (admissible M.compile)).trans (reduction_lists M)

theorem infinite_binary : (smallest M).Unrestricted ↔ ∃ env, M.Solves env :=
  (smallest M).same.trans (rational_binary M)

end JCA.RationalWire

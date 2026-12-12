import JCA.RationalWire.Final
import JCA.RationalCode.Compiler

namespace JCA.RationalWire
open RationalTrees RationalReplay
variable {X Q Y : Type}

def fixedAlphabet : Alphabet RationalCode.rank := ⟨.atom,rfl,.fork,rfl⟩

section
variable [DecidableEq X] (xs : Binary.Cover X) (qs : Binary.Cover Q)
    (p : Bool → PinsFor X Q) (C : Bool → System X (Q ⊕ X))

def fixed :=
  fixedAlphabet.plain (roster xs qs).items
    (RationalCode.pin xs ∘ side p false)
    (RationalCode.pin xs ∘ side p true)
    (RationalCode.equations xs (output xs false (C false)))
    (RationalCode.equations xs (output xs true (C true)))

theorem fixed_iff (ok : Admissible p) :
    (fixed xs qs p C).Yes ↔ compile xs qs p C :=
  (fixedAlphabet.valid ..).trans (RationalCode.compile_iff xs qs p C ok)

end

variable {I C : Type} [DecidableEq I] [DecidableEq C] [DecidableEq X] (M : Chains.System I C X)

def compact :=
  fixed M.compile.coords M.compile.slots
    (RationalTransfer.pin M.compile) (RationalTransfer.conclusion M.compile)

/-- All four equations use one fixed alphabet of thirteen symbols.
    The alphabet does not depend on the number of goals, source
    constants, or substitution variables. -/
theorem reduction_fixed : (compact M).Yes ↔ ∃ env, M.Solves env :=
  (fixed_iff _ _ _ _ (admissible M.compile)).trans (reduction_lists M)

end JCA.RationalWire

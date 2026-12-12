import JCA.RationalWire.Binary
import JCA.Chains.Reduction

namespace JCA.RationalWire
open RationalTrees RationalReplay
variable {X Q Y : Type}

open Chains Binary Binary.Problem

variable {I C : Type} [DecidableEq I] [DecidableEq C] (M : Chains.System I C X)

/-- Two rational implications over a signature independent of the
    ground terms and hypothesis lists of the source. -/
def source := encoded M.compile

abbrev PlainName (I X : Type) := Coord (Option I × X) Goal

theorem source_iff (det : Detects (PlainName I X)) (supply : Supplies (PlainName I X)) :
    source M ↔ ∃ env, M.Solves env :=
  (finite_iff M.compile (Chains.atom none M.base) det supply).trans M.reduction

def signature : Binary.Cover (Letter (PlainName I X)) := Pins.letters M.compile.coords

omit [DecidableEq I] in
theorem arity_bound (f : Letter (PlainName I X)) : arity f ≤ 4 := by
  cases f <;> simp [RationalTrees.arity]

theorem signature_size : (signature M).items.length = 5 + M.compile.coords.items.length * 384 :=
  Pins.letters_count _

end JCA.RationalWire

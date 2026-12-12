import JCA.RationalWire.Minimal
import JCA.RationalWire.Controls
import JCA.RationalWire.Counts
import JCA.RationalSearch.Plain
import JCA.Programs.Enumerate

namespace JCA.RationalWire
open RationalTrees RationalReplay
variable {X Q Y : Type}

def bits : Binary.Cover Bool := ⟨[false,true],by intro b; cases b <;> simp⟩

variable {I C : Type} [DecidableEq I] [DecidableEq C] [DecidableEq X] (M : Chains.System I C X)

def variables := (roster M.compile.coords M.compile.slots).sum (internals M.compile.coords)

omit [DecidableEq X] in
theorem length_variables : (variables M).items.length =
    M.compile.slots.items.length + M.compile.coords.items.length * 1537 := by
  rw [variables,sum_count,slot_count,ordinary_count]
  omega

attribute [local instance] Programs.Fixed.sameSlot

set_option synthInstance.maxSize 1024

def find := RationalSearch.packedStage bits (variables M) minimal (smallest M)

theorem search_iff : (∃ n, (find M n).isSome = true) ↔ ∃ env, M.Solves env :=
  (RationalSearch.packed_iff ..).trans (rational_binary M)

theorem compact_search :
    (∃ n, (RationalSearch.packedStage RationalCode.alphabet (variables M)
      fixedAlphabet (compact M) n).isSome = true) ↔ ∃ env, M.Solves env :=
  (RationalSearch.packed_iff ..).trans (reduction_fixed M)

open Chains.Controls

theorem negative : ¬ (smallest (conflict false)).Unrestricted :=
  fun h => rejected ((reduction_fixed _).mpr ((infinite_binary _).mp h))

theorem positive : (smallest (conflict true)).Yes :=
  (rational_binary _).mpr ((reduction_fixed _).mp accepted)

end JCA.RationalWire

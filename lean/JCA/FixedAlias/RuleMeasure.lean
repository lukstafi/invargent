import JCA.FixedAlias.RuleCount
import JCA.FixedAlias.RuleInput
import JCA.FixedAlias.RuleSystem

namespace JCA.FixedAlias
open Chains TwoRigid Turing

variable {C S : Type} [DecidableEq C] [DecidableEq S]

/-- All costs other than the one input occurrence. The terms are
    constant overhead, header, ground right sides and left sides,
    and the count of entries in the right hypothesis list. -/
def fixedCost (P : Spec C S) :=
  20 + checkCost P P.accept + groundCost P +
    (3 * P.machine.constants.items.length + P.machine.states.items.length ^ 2)

theorem measured (P : Spec C S) (t : Data C) :
    (TinyRigid.system ⟨[()],fun _ => .head _⟩ () (table P)
      (code P (.leaf (.check false P.accept))) (code P (dst false t))).writtenSize =
    fixedCost P + outputCost P t := by
  rw [system_size,right_nodes,TwoVars.ShortLean.right_length,dst_nodes,fixedCost]
  have h : (code P (.leaf (.check false P.accept))).nodes = checkCost P P.accept :=
    state_nodes P _
  rw [h]
  omega

variable {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : Machine Q A) (qs : Binary.Cover Q) (as : Binary.Cover A)

/-- Count the input tree with no unary expansion. -/
def inputCost (w : List A) :=
  let m := compile M qs as
  outputCost (TinyRigid.P M qs as) (TwoVars.paint m 0 (StackLog.record m (start M w)))

/-- Cache this value to measure many words for the same machine. -/
def emptyCost := fixedCost (TinyRigid.P M qs as) + inputCost M qs as []

def measure (w : List A) := fixedCost (TinyRigid.P M qs as) + inputCost M qs as w

theorem input_measured (w : List A) : (input M qs as w).nodes = inputCost M qs as w :=
  dst_nodes _ _

theorem target_measured (w : List A) : (target M qs as w).writtenSize = measure M qs as w :=
  measured _ _

theorem measure_eq (w : List A) :
    measure M qs as w = emptyCost M qs as + (w.map (cost M qs as)).sum := by
  rw [← target_measured,target_exact M qs as w,target_measured]
  rfl

end JCA.FixedAlias

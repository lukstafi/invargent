import JCA.TwoVars.RuleSystem
import JCA.TwoVars.RulePalette

namespace JCA.TwoVars
open Chains Stacks StackLog

/-- State and symbol cover lengths q and a, edge count m, and total
    stack lengths n and r at the beginning and end of the run. -/
def stackSize (q a m n r : Nat) :=
  let c := 3 * ((5 + q + 3*a + m) + 1)
  let s := 4 + 3 * (7 + 3*a + 2*m)
  115 + 2*n + 12*r + 62*c + 2*s + 10*s^2 + 12*a

theorem stackSize_mono (q a m k n r : Nat) (h : m ≤ k) :
    stackSize q a m n r ≤ stackSize q a k n r := by
  have pow := Nat.pow_le_pow_left
    (show 4 + 3*(7 + 3*a + 2*m) ≤ 4 + 3*(7 + 3*a + 2*k) by omega) 2
  simp only [stackSize]
  omega

variable {Q A : Type} [DecidableEq A] (M : List (Edge Q A))
    (qs : Binary.Cover Q) (as : Binary.Cover A) (x z : Config Q A)

theorem written_stack :
    (system (spec M z qs as) (paint M 0 (record M x))).writtenSize =
      stackSize qs.items.length as.items.length M.length
        (TwoRigid.Log.cells x) (TwoRigid.Log.cells z) := by
  rw [written_size,paint_nodes,TwoRigid.Log.record_nodes,Nat.add_assoc _ _ ((spec M z qs as).viewNodes true),
    views_sum]
  change 74 + _ + 60 * (inks M qs as).items.length + 2 * (tags M as).items.length +
    10 * (tags M as).items.length ^ 2 + _ = _
  rw [ink_count,tag_count,tokens_length,states_length]
  simp only [stackSize]
  omega

end JCA.TwoVars

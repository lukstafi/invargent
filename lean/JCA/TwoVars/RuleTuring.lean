import JCA.TwoVars.RuleStacks
import JCA.TwoVars.Halting
import JCA.Turing.Size

/- Explicit costs of the two-variable halting reduction. -/
namespace JCA.TwoVars
open Chains Turing

/-- q states, a alphabet entries, d defined transitions and n input
    symbols. The counts include any repeated cover entries. -/
def size (q a d n : Nat) :=
  stackSize (3 + q * (2 + a * 2)) a (2 * (a + 1) + q * (3 * a + 2) + d) n 0

def bound (q a n : Nat) := size q a (q * a) n

variable {Q A : Type} [DecidableEq A] (M : Machine Q A)
    (qs : Binary.Cover Q) (as : Binary.Cover A)

theorem instance_size (w : List A) :
    (instanceOf M qs as w).writtenSize =
      size qs.items.length as.items.length (entries M as qs.items) w.length := by
  rw [instanceOf,pair,written_stack,states_length,edges_length]
  simp [size,TwoRigid.Log.cells,start,goal]

theorem instance_bound (w : List A) :
    (instanceOf M qs as w).writtenSize ≤ bound qs.items.length as.items.length w.length := by
  rw [instance_size]
  exact stackSize_mono _ _ _ _ _ _ (Nat.add_le_add_left (entries_bound M as _) _)

theorem input_cost (w : List A) :
    (instanceOf M qs as w).writtenSize =
      (instanceOf M qs as []).writtenSize + 2 * w.length := by
  rw [instance_size,instance_size,List.length_nil]
  simp only [size,stackSize]
  omega

theorem input_nodes (w : List A) :
    ((instanceOf M qs as w).rhs true).nodes = 27 + 2 * w.length := by
  rw [instanceOf,pair,rhs_true_nodes,paint_nodes,TwoRigid.Log.record_nodes]
  simp [TwoRigid.Log.cells,start]
  omega

/-- The two left sides, the first right side and all but the input
    occurrence on the second right side have constant size. -/
theorem goal_nodes (w : List A) :
    (((instanceOf M qs as w).goalsWritten).flatMap subterms).length = 50 + 2 * w.length := by
  let R := instanceOf M qs as w
  have eq : R.goalsWritten = [R.lhs false,R.rhs false,R.lhs true,R.rhs true] := rfl
  have lhs (i : Bool) : (R.lhs i).nodes = 1 := rfl
  have first : (R.rhs false).nodes = 21 := rfl
  have second : (R.rhs true).nodes = 27 + 2 * w.length := input_nodes M qs as w
  change (R.goalsWritten.flatMap subterms).length = _
  rw [eq]
  simp only [List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_nil,
    TwoRigid.Spec.nodes_subterms,lhs,first,second]
  omega

end JCA.TwoVars

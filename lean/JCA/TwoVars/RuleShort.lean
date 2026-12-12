import JCA.TwoVars.Short
import JCA.TwoVars.RuleComparison

/- Dropping the guards leaves two forks on the second right side.
   All ground hypotheses and their written costs are preserved. -/
namespace JCA.TwoVars.Short
open Chains TwoRigid
variable {C S X : Type} (P : Spec C S) (x : Data C)

private theorem literal_nodes (t : Data C) :
    (TreeTest.literal (X := X) t).nodes = t.nodes := by
  induction t <;> simp_all [TreeTest.literal,Data.nodes]

theorem lhs_nodes (side : Bool) : ((system P x).lhs side).nodes = 1 := rfl
theorem rhs_false_nodes : ((system P x).rhs false).nodes = 3 := rfl

theorem rhs_true_nodes : ((system P x).rhs true).nodes = 4 + x.nodes := by
  simp [system,a,Data.nodes,literal_nodes,dst,Spec.nodes_inject]
  omega

theorem written_size :
    (system P x).writtenSize + 36 = (TwoVars.system P x).writtenSize := by
  rw [written_for P _ rfl rfl rfl rfl,lhs_nodes,rhs_false_nodes,lhs_nodes,rhs_true_nodes,
    TwoVars.written_size]
  omega

open Turing
variable {Q A : Type} [DecidableEq A] (M : Machine Q A)
    (qs : Binary.Cover Q) (as : Binary.Cover A)

theorem instance_size (w : List A) :
    (instanceOf M qs as w).writtenSize + 36 =
      size qs.items.length as.items.length (entries M as qs.items) w.length :=
  (written_size _ _).trans (TwoVars.instance_size M qs as w)

theorem instance_bound (w : List A) :
    (instanceOf M qs as w).writtenSize + 36 ≤ bound qs.items.length as.items.length w.length :=
  Nat.le_trans (Nat.le_of_eq (written_size _ _)) (TwoVars.instance_bound M qs as w)

theorem input_cost (w : List A) :
    (instanceOf M qs as w).writtenSize =
      (instanceOf M qs as []).writtenSize + 2 * w.length := by
  have hw := instance_size M qs as w
  have h := instance_size M qs as []
  simp only [size,stackSize,List.length_nil] at h hw
  omega

theorem input_nodes (w : List A) :
    ((instanceOf M qs as w).rhs true).nodes = 9 + 2 * w.length := by
  rw [instanceOf,pair,rhs_true_nodes,paint_nodes,TwoRigid.Log.record_nodes]
  simp [TwoRigid.Log.cells,start]
  omega

theorem goal_nodes (w : List A) :
    ((instanceOf M qs as w).goalsWritten.flatMap subterms).length = 14 + 2 * w.length := by
  let R := instanceOf M qs as w
  have eq : R.goalsWritten = [R.lhs false,R.rhs false,R.lhs true,R.rhs true] := rfl
  have lhs (i : Bool) : (R.lhs i).nodes = 1 := rfl
  have first : (R.rhs false).nodes = 3 := rfl
  have second : (R.rhs true).nodes = 9 + 2 * w.length := input_nodes M qs as w
  change (R.goalsWritten.flatMap subterms).length = _
  rw [eq]
  simp only [List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_nil,
    Spec.nodes_subterms,lhs,first,second]
  omega

end JCA.TwoVars.Short

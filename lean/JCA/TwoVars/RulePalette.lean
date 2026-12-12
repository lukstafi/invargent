import JCA.TwoVars.Complete
import JCA.TwoRigid.RuleStacks

/- The parser has three copies of the original stack parser. A colour
   adds one terminal to the constants and one tape tag to the states.
   The state rejecting malformed combinations is shared. -/
namespace JCA.TwoVars
open Chains Stacks StackLog
variable {Q A : Type} (M : List (Edge Q A))
    (qs : Binary.Cover Q) (as : Binary.Cover A) (z : Config Q A)

private theorem three : hues.items = [0,1,2] := rfl

theorem ink_count : (inks M qs as).items.length =
    3 * ((tokens M qs as).items.length + 1) := by
  simp [inks,three]
  omega

theorem tag_count : (tags M as).items.length = 4 + 3 * (states M as).items.length := by
  simp [tags,three]
  omega

theorem paint_nodes (i : Hue) (t : Log M) : (paint M i t).nodes = t.nodes :=
  TwoRigid.Spec.nodes_inject _ _

private theorem sumAppend (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs <;> simp_all [Nat.add_assoc]

variable [DecidableEq A]

theorem view_nodes (b : Bool) :
    (spec M z qs as).viewNodes b = 3 * ((TwoRigid.Log.spec M qs as z).viewNodes b +
      if b then 1 else 7 + 2 * TwoRigid.Log.cells z) := by
  let f := fun c : Ink M => (view M z b c).nodes
  let group := fun i : Hue => (Sum.inr i : Ink M) ::
    (tokens M qs as).items.map (fun c => .inl (i,c))
  have one (i : Hue) :
      ((group i).map f).sum = (TwoRigid.Log.spec M qs as z).viewNodes b +
        if b then 1 else 7 + 2 * TwoRigid.Log.cells z := by
    change _ = ((tokens M qs as).items.map fun c => (image M z b c).nodes).sum + _
    simp only [group,f,List.map_cons,List.map_map,Function.comp_def,view,
      List.sum_cons,paint_nodes]
    cases b <;> simp [Data.nodes,endmark,paint_nodes,TwoRigid.Log.record_nodes] <;> omega
  have parts : (inks M qs as).items = group 0 ++ group 1 ++ group 2 := by
    change hues.items.flatMap group = _
    rw [three]
    simp
  change ((inks M qs as).items.map f).sum = _
  rw [parts,List.map_append,List.map_append,sumAppend,sumAppend,one,one,one]
  omega

theorem views_sum :
    (spec M z qs as).viewNodes false + (spec M z qs as).viewNodes true =
      2 * (inks M qs as).items.length + 12 * as.items.length +
      36 + 12 * TwoRigid.Log.cells z := by
  rw [view_nodes,view_nodes,TwoRigid.Log.left_nodes,TwoRigid.Log.right_nodes,ink_count]
  simp only [Bool.false_eq_true,if_false,if_true]
  omega

end JCA.TwoVars

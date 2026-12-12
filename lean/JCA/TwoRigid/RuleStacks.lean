import JCA.TwoRigid.RuleSystem

/- For stack runs, each configuration contributes two tree nodes
   per stack symbol. Pushes and pops distribute one unit between the
   two readings. The end marker appends the target configuration once. -/
namespace JCA.TwoRigid.Log
open Chains Stacks StackLog
variable {Q A : Type} (M : List (Edge Q A))
    (qs : Binary.Cover Q) (as : Binary.Cover A) (x z : Config Q A)

private theorem extend_nodes (w : List A) (t : StackLog.Log M) :
    (extend M w t).nodes = t.nodes + 2 * w.length := by
  induction w generalizing t with
  | nil => simp [extend]
  | cons a w ih =>
    rw [extend,ih,Data.nodes,Data.nodes,List.length_cons]
    omega

theorem word_nodes (w : List A) : (word M w).nodes = 1 + 2 * w.length := by
  rw [word,extend_nodes,Data.nodes]

def cells (c : Config Q A) := c.left.length + c.right.length

theorem record_nodes : (record M x).nodes = 5 + 2 * cells x := by
  simp only [record,Data.nodes,word_nodes,cells]
  omega

private theorem sumAppend (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs <;> simp_all [Nat.add_assoc]

private theorem sumConstant {B : Type} (xs : List B) (k : Nat) :
    (xs.map (fun _ => k)).sum = k * xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih,Nat.mul_succ,Nat.add_comm]

variable [DecidableEq A]

theorem left_nodes : (spec M qs as z).viewNodes false =
    (tokens M qs as).items.length + 2 * as.items.length + 6 + 2 * cells z := by
  rw [tokens_length]
  simp [Spec.viewNodes,spec,parser,tokens,ops,List.map_map,Function.comp_def,image,
    Data.nodes,word_nodes,record_nodes,sumAppend,sumConstant,indices]
  omega

theorem right_nodes : (spec M qs as z).viewNodes true =
    (tokens M qs as).items.length + 2 * as.items.length := by
  rw [tokens_length]
  simp [Spec.viewNodes,spec,parser,tokens,ops,List.map_map,Function.comp_def,image,
    Data.nodes,word_nodes,sumAppend,sumConstant,indices]
  omega

/-- Constants, parser states and stack symbols count their enumerations.
    Repeated entries incur the same cost as distinct ones. -/
def size (q a m t : Nat) :=
  let c := 5 + q + 3 * a + m
  let s := 7 + 3 * a + 2 * m
  183 + 2 * t + 59 * c + 2 * s + 10 * s ^ 2 + 4 * a

theorem written_size : (system M qs as x z).writtenSize =
    size qs.items.length as.items.length M.length (cells x + cells z) := by
  rw [system,Spec.written_size,record_nodes,left_nodes,right_nodes,tokens_length]
  change 172 + _ + 57 * (tokens M qs as).items.length +
    2 * (states M as).items.length + 10 * (states M as).items.length ^ 2 + _ + _ = _
  rw [tokens_length,states_length]
  simp only [size]
  omega

end JCA.TwoRigid.Log

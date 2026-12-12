import JCA.TinyRigid.RuleSize
import JCA.TinyRigid.Stream

namespace JCA.TinyRigid
open Chains Turing TwoRigid
variable {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : Machine Q A) (qs : Binary.Cover Q) (as : Binary.Cover A)

def cost (u : A) :=
  2 * (P M qs as).symbols.number (.output false (.inl (0,.symbol u))) + 6

theorem cost_saving (u : A) : cost M qs as u + 6 = RigidCode.cost M qs as u := rfl

theorem cost_range (u : A) :
    6 ≤ cost M qs as u ∧ cost M qs as u + 6 ≤
      2 * RigidCode.expansion qs.items.length as.items.length := by
  rw [cost_saving]
  exact ⟨by unfold cost; omega,(RigidCode.cost_range M qs as u).2⟩

theorem push_nodes (u : A) (t : Bin) :
    (push M qs as t u).nodes = t.nodes + cost M qs as u := by
  change (code (P M qs as).symbols (.leaf (.output false (.inl (0,.symbol u))))).nodes +
    t.nodes + 1 = _
  rw [leaf_nodes,cost]
  omega

theorem fold_nodes (w : List A) (t : Bin) :
    (w.foldl (push M qs as) t).nodes = t.nodes + (w.map (cost M qs as)).sum := by
  induction w generalizing t with
  | nil => simp
  | cons u w ih =>
    rw [List.foldl_cons,ih,push_nodes,List.map_cons,List.sum_cons]
    omega

theorem input_exact (w : List A) :
    (input M qs as w).nodes =
      (input M qs as []).nodes + (w.map (cost M qs as)).sum := by
  rw [← online,← online,stream,stream,Data.nodes,fold_nodes]
  simp only [Data.nodes,List.foldl_nil]
  omega

theorem input_range (w : List A) :
    (input M qs as []).nodes + 6*w.length ≤ (input M qs as w).nodes ∧
    (input M qs as w).nodes + 6*w.length ≤
      (input M qs as []).nodes + (2 * RigidCode.expansion qs.items.length as.items.length) *
        w.length := by
  rw [input_exact M qs as w]
  induction w with
  | nil => simp
  | cons u w ih =>
    have := cost_range M qs as u
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,Nat.mul_succ]
    omega

omit [DecidableEq Q] [DecidableEq A] in
theorem raw_nodes (w : List A) : (raw M qs as w).nodes = 5 + 2*w.length := by
  rw [raw,dst,Spec.nodes_inject,TwoVars.paint_nodes,TwoRigid.Log.record_nodes]
  simp [TwoRigid.Log.cells,start]

theorem input_saving (w : List A) :
    (input M qs as w).nodes + 14 + 6*w.length =
      (RigidCode.code (P M qs as).symbols (raw M qs as w)).nodes := by
  have h := code_saving (P M qs as).symbols (raw M qs as w)
  rw [raw_nodes] at h
  unfold input
  omega

theorem input_bound (w : List A) :
    (input M qs as w).nodes ≤ factor (P M qs as).symbols * (5 + 2*w.length) := by
  rw [← raw_nodes M qs as w]
  exact code_nodes _ _

theorem target_exact (w : List A) :
    (target M qs as w).writtenSize =
      (target M qs as []).writtenSize + (w.map (cost M qs as)).sum := by
  rw [target,target,system_size,system_size,input_exact M qs as w]
  omega

end JCA.TinyRigid

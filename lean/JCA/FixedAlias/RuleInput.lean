import JCA.FixedAlias.RuleSize

/- An input uses output symbols only. These receive ordinary numeral
   markers, so the cost of a new letter is one marker and one fork. -/
namespace JCA.FixedAlias
open Chains TwoRigid Turing

variable {C S : Type} [DecidableEq C] [DecidableEq S]

/-- Compared with the earlier fork-preserving representation, each
    output leaf costs two more nodes. A full binary tree with m nodes
    has (m+1)/2 leaves. -/
theorem output_nodes (P : Spec C S) (b : Bool) (t : Data C) :
    (code P (dst b t)).nodes =
      (TinyRigid.code P.symbols (dst b t)).nodes + t.nodes + 1 := by
  induction t with
  | leaf c =>
    change (Data.fork (index (P.symbols.number (.output b c))) a).nodes =
      (TinyRigid.code P.symbols (.leaf (.output b c))).nodes + (Data.leaf c).nodes + 1
    simp only [Data.nodes,index_nodes,a,TinyRigid.leaf_nodes]
  | fork l r ih jh =>
    change (code P (dst b l)).nodes + (code P (dst b r)).nodes + 1 =
      ((TinyRigid.code P.symbols (dst b l)).nodes +
        (TinyRigid.code P.symbols (dst b r)).nodes + 1) + (l.nodes + r.nodes + 1) + 1
    omega

variable {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : Machine Q A) (qs : Binary.Cover Q) (as : Binary.Cover A)

theorem header_nodes :
    (header M qs as).nodes = (TinyRigid.header M qs as).nodes + 2 := by
  let p := TinyRigid.P M qs as
  change (Data.fork (index (p.symbols.number (.check false p.accept))) a).nodes =
    (TinyRigid.code p.symbols (.leaf (.check false p.accept))).nodes + 2
  rw [Data.nodes,index_nodes,a,Data.nodes,TinyRigid.leaf_nodes]

theorem input_nodes (w : List A) :
    (input M qs as w).nodes = (TinyRigid.input M qs as w).nodes + 6 + 2*w.length := by
  let m := compile M qs as
  let t := TwoVars.paint m 0 (StackLog.record m (start M w))
  have h : t.nodes = 5 + 2*w.length := by
    rw [← TinyRigid.raw_nodes M qs as w,TinyRigid.raw,dst,Spec.nodes_inject]
  change (code (TinyRigid.P M qs as) (dst false t)).nodes = _
  rw [output_nodes,h]
  change (TinyRigid.input M qs as w).nodes + _ + _ = _
  omega

theorem input_saving (w : List A) :
    (input M qs as w).nodes + 8 + 4*w.length =
      (RigidCode.code (TinyRigid.P M qs as).symbols (TinyRigid.raw M qs as w)).nodes := by
  rw [input_nodes,← TinyRigid.input_saving]
  omega

def cost (u : A) :=
  2 * (TinyRigid.P M qs as).symbols.number (.output false (.inl (0,.symbol u))) + 8

theorem cost_eq (u : A) : cost M qs as u = TinyRigid.cost M qs as u + 2 := rfl

theorem cost_range (u : A) :
    8 ≤ cost M qs as u ∧ cost M qs as u + 4 ≤
      2 * RigidCode.expansion qs.items.length as.items.length := by
  rw [cost_eq]
  have := TinyRigid.cost_range M qs as u
  omega

theorem input_exact (w : List A) :
    (input M qs as w).nodes =
      (input M qs as []).nodes + (w.map (cost M qs as)).sum := by
  have delta : (w.map (cost M qs as)).sum =
      (w.map (TinyRigid.cost M qs as)).sum + 2*w.length := by
    induction w with
    | nil => simp
    | cons u w ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,cost_eq,ih,List.length_cons]
      omega
  rw [input_nodes,input_nodes,TinyRigid.input_exact M qs as w,delta,List.length_nil]
  omega

theorem target_exact (w : List A) :
    (target M qs as w).writtenSize =
      (target M qs as []).writtenSize + (w.map (cost M qs as)).sum := by
  rw [target,target,TinyRigid.system_size,TinyRigid.system_size,input_exact M qs as w]
  omega

theorem target_range (w : List A) :
    (target M qs as []).writtenSize + 8*w.length ≤ (target M qs as w).writtenSize ∧
    (target M qs as w).writtenSize + 4*w.length ≤ (target M qs as []).writtenSize +
      (2 * RigidCode.expansion qs.items.length as.items.length) * w.length := by
  rw [target_exact M qs as w]
  induction w with
  | nil => simp
  | cons u w ih =>
    have := cost_range M qs as u
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,Nat.mul_succ,Nat.mul_succ]
    omega

end JCA.FixedAlias

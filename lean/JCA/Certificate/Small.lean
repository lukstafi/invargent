import JCA.Certificate.Inspect

namespace JCA.Certificate
open Pattern
variable {S : Type} {rank : S → Nat} {n : Nat} {η : Inputs rank n}
    {U : Fin n → Prop} {D C : Constraint rank (Fin n)} {B : Bodies rank n}

def inspectionsBound (n m L : Nat) := n * (2 * L) + m

/-- Inspect a shallow strategy once more, keeping both sides of every
    walked path and the instantiated written nodes. All other subtrees
    will use canonical expressions over their own permitted generators. -/
theorem share (A : Alphabet rank) (W : Written D C) (ok : Good U D C B η)
    {L r : Nat} (shallow : Shallow (D.map (Eqn.map B)) η L) (arity : ∀ g, rank g ≤ r) :
    ∃ B' η', Good U D C B' η' ∧
      Small B' (rebuildBound n (inspectionsBound n W.nodes.length L) r) := by
  obtain ⟨ps,run,len⟩ := guided_fin ok.active
  have solved := (run.mgu.entails A).mp ok.relevance
  obtain ⟨M,h,bound,ptr,replay⟩ := inspected run ok.active shallow
  let keep := M ++ W.nodes.map (sub B)
  have size : keep.length ≤ inspectionsBound n W.nodes.length L := by
    simp only [keep,List.length_append,List.length_map]
    exact Nat.add_le_add_right (Nat.le_trans bound (Nat.mul_le_mul_right _ len)) _
  obtain ⟨z⟩ := has_zero A.base
  obtain ⟨R,limit⟩ := rebuild z (compose ps) keep arity
  have kept : Preserves M R.change :=
    R.preserves.smaller (fun _ mem => List.mem_append_left _ mem)
  have syn : W.KeepsSyntax B R.change := by
    intro g args mem
    exact R.node (g := g) (args := fun i => (args i).sub B)
      (List.mem_append_right _ (List.mem_map.mpr ⟨_,mem,rfl⟩))
  refine ⟨fun x => R.change (B x),fun x => (R.ν x).eval η,
    ⟨changed_scope ok.scope _ R.hole (fun _ _ occ => R.scope occ),?_,?_⟩,
    (limit B).weaken (rebuildBound_mono (Nat.le_refl _) size (Nat.le_refl _))⟩
  · exact (W.eval_changed B syn W.premise _).mpr (R.satisfied run.unifies η)
  · intro θ active
    apply (W.eval_changed B syn W.goal _).mpr
    exact R.transfer ptr (run.ground ok.active) solved θ
      (replay R.change θ kept ((W.eval_changed B syn W.premise _).mp active))

def certificateBound (n m r : Nat) :=
  rebuildBound n (inspectionsBound n m (depthBound n m)) r

/-- FSCD prop:certificate. For any input term DAG with m nodes, n prefix
    variables and maximum arity r, existence of an equation answer is
    equivalent to the MGU test on a strategy with an explicit polynomial
    bound on the number of nodes in one shared graph. -/
theorem certificate (A : Alphabet rank) (U : Fin n → Prop) (W : Written D C)
    {r : Nat} (arity : ∀ g, rank g ≤ r) :
    HasPrefixAnswer U (fun _ : Unit => D) (fun _ => C) ↔
      ∃ B, Strategy U B ∧ Checks D C B ∧ Small B (certificateBound n W.nodes.length r) := by
  constructor
  · intro answer
    obtain ⟨_,_,ok⟩ := (good_iff A U D C).mp answer
    obtain ⟨_,_,reduced,shallow,_⟩ := shorten A W ok
    obtain ⟨B,θ,final,small⟩ := share A W reduced shallow arity
    exact ⟨B,final.scope,(check_iff A).mp ⟨⟨θ,final.active⟩,final.relevance⟩,small⟩
  · rintro ⟨B,scope,check,_⟩
    exact (term_strategy U A D C).mpr ⟨B,scope,check⟩

end JCA.Certificate

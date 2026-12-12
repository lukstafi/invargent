import JCA.LinearExamples.Depth

namespace JCA.LinearExamples
open Pattern Certificate
variable {S B : Type} {rank : S → Nat} {n m r : Nat}
    {D C : Constraint rank (Fin n)} {U : Fin n → Prop}
    {es : Samples rank (Fin n) B} {P : Tuple rank n m} {η : Inputs rank m}

def Shared (P : Tuple rank n m) (k : Nat) :=
  ∃ ts, Closed ts ∧ (∀ i, P i ∈ ts) ∧ ts.length ≤ k

theorem restrict {f : Term rank m → Term rank m} {k : Nat} (le : n ≤ m)
    (small : ∀ b : Bodies rank m, Small (f ∘ b) k) (P : Tuple rank n m) :
    Shared (f ∘ P) k := by
  let b : Bodies rank m := fun i => if h : i.val < n then P ⟨_,h⟩ else hole i
  obtain ⟨ts,cl,roots,len⟩ := small b
  refine ⟨ts,cl,fun i => ?_,len⟩
  have root := roots (Fin.castLE le i)
  have eq : b (Fin.castLE le i) = P i := dif_pos i.isLt
  rwa [Function.comp_apply,eq] at root

theorem share (A : Alphabet rank) (W : Written D C) (nd : Independent (names n) es)
    (le : n ≤ m) (ok : Solution U D C es P η)
    {L : Nat} (shallow : Shallow (D.map (Eqn.map P)) η L) (arity : ∀ g, rank g ≤ r) :
    ∃ P' η', Solution U D C es (m := m) P' η' ∧
      Shared P' (rebuildBound m
        (inspectionsBound m (retained W.nodes.length (volume (names n) es)) L) r) := by
  obtain ⟨M,ml,tr⟩ := track A.base (coords n) nd ok.covers
  obtain ⟨ps,run,len⟩ := guided_fin ok.active
  have solved := (run.mgu.entails A).mp ok.relevance
  obtain ⟨N,h,bound,ptr,replay⟩ := inspected run ok.active shallow
  let keep := N ++ retain W P M
  have size : keep.length ≤ inspectionsBound m (retained W.nodes.length (volume (names n) es)) L := by
    rw [show keep = N ++ retain W P M from rfl,List.length_append]
    exact Nat.add_le_add (Nat.le_trans bound (Nat.mul_le_mul_right _ len)) (keep_length W P ml)
  obtain ⟨z⟩ := has_zero A.base
  obtain ⟨R,limit⟩ := rebuild z (compose ps) keep arity
  have walk : Preserves N R.change :=
    R.preserves.smaller (fun _ mem => List.mem_append_left _ mem)
  have kept : Preserves (retain W P M) R.change :=
    R.preserves.smaller (fun _ mem => List.mem_append_right _ mem)
  obtain ⟨fr,ex⟩ := side kept (fun _ _ occ => R.scope occ) ok.fresh tr
  refine ⟨R.change ∘ P,fun x => (R.ν x).eval η,⟨fr,ex,?_,?_⟩,
    restrict le (fun b => (limit b).weaken
      (rebuildBound_mono (Nat.le_refl _) size (Nat.le_refl _))) P⟩
  · exact (changed kept W.premise _).mpr (R.satisfied run.unifies η)
  · intro θ active
    apply (changed kept W.goal _).mpr
    exact R.transfer ptr (run.ground ok.active) solved θ
      (replay R.change θ walk ((changed kept W.premise _).mp active))

end JCA.LinearExamples

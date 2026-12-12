import JCA.LinearExamples.Marks

namespace JCA.LinearExamples
open Pattern Certificate
variable {S B : Type} {rank : S → Nat} {n m r : Nat}
    {D C : Constraint rank (Fin n)} {U : Fin n → Prop}
    {es : Samples rank (Fin n) B} {P : Tuple rank n m} {η : Inputs rank m}

def retained (w v : Nat) := w + v

def height (m w v r : Nat) := (m + retained w v * (r+1)) * (m+1)

theorem keep_length (W : Written D C) (P : Tuple rank n m) {M : List (Term rank m)}
    {v : Nat} (ml : M.length ≤ v) : (retain W P M).length ≤ retained W.nodes.length v := by
  simp only [retain,List.length_append,List.length_map]
  exact Nat.add_le_add_left ml _

theorem shorten (A : Alphabet rank) (arity : ∀ g, rank g ≤ r)
    (W : Written D C) (nd : Independent (names n) es)
    (ok : Solution U D C es P η) :
    ∃ P' η', Solution U D C es (m := m) P' η' ∧
      Shallow (D.map (Eqn.map P')) η' (height m W.nodes.length (volume (names n) es) r) := by
  obtain ⟨M,ml,tr⟩ := track A.base (coords n) nd ok.covers
  let K := retain W P M
  obtain ⟨ps,run,len⟩ := guided_fin ok.active
  have solved := (run.mgu.entails A).mp ok.relevance
  obtain ⟨choices,correct,bound,replay⟩ :=
    collect (inputs K η) (roots η W P M) ok.active run
  obtain ⟨pack⟩ := packing_of A.base
  let Q := plan K η pack choices correct
  have kept : Preserves K Q.project := plan_preserves _ _ _ _ _
  obtain ⟨fr,ex⟩ := side kept Q.scope ok.fresh tr
  refine ⟨Q.project ∘ P,Q.witness,⟨fr,ex,?_,?_⟩,?_⟩
  · exact (changed kept W.premise _).mpr (Q.consistency ok.active)
  · intro θ pre
    apply (changed kept W.goal _).mpr
    exact Q.relevance θ (replay choices (fun _ _ h => h)) solved
      ((changed kept W.premise θ).mp pre)
  · intro f mf
    obtain ⟨e,mem,rfl⟩ := List.mem_map.mp mf
    have lhs := (W.premise e mem).1
    change ((e.lhs.sub (Q.project ∘ P)).eval Q.witness).depth ≤ _
    rw [syntax_sub kept _ lhs]
    apply Nat.le_trans (Q.depth m (fun v => Nat.le_trans (bound v) len) _
      (marked K η (written W P M lhs)))
    apply Nat.mul_le_mul_right
    exact Nat.le_trans (length_values K η arity)
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (keep_length W P ml)) _)

end JCA.LinearExamples

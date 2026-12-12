import JCA.DAG.Dependencies

namespace JCA.DAG.Graph
variable {S X I : Type} {rank : S → Nat} (G : Graph rank X I)

/-- The residual variable is named by the whole equivalence class.
    Choosing one forced constructor per class is only a proof device. -/
def Forces (C : I → Prop) (a : (f : S) × (Fin (rank f) → I)) :=
  ∃ j, C j ∧ G.read j = .node a.1 a.2

noncomputable def view (C : I → Prop) : Gate rank (I → Prop) I := by
  classical
  exact if h : ∃ a, G.Forces C a then .node h.choose.1 h.choose.2 else .input C

variable {G} {C : I → Prop}

theorem view_input {U : I → Prop} (h : G.view C = .input U) :
    U = C ∧ ¬∃ a, G.Forces C a := by
  unfold view at h
  split at h
  · contradiction
  · rename_i no
    exact ⟨(Gate.input.inj h).symm,no⟩

theorem view_node {f : S} {a : Fin (rank f) → I} (h : G.view C = .node f a) :
    ∃ j, C j ∧ G.read j = .node f a := by
  unfold view at h
  split at h
  · rename_i seen
    cases h
    exact seen.choose_spec
  · contradiction

variable [DecidableEq S] [DecidableEq X] [DecidableEq I] {D : Edges I}

theorem view_dep {i : I} {f : S} {a : Fin (rank f) → I}
    (h : G.view (G.Known D i) = .node f a) (b : Fin (rank f)) :
    G.Dep D (a b) i := by
  obtain ⟨j,eq,gate⟩ := view_node h
  exact ⟨j,eq,by rw [gate]; exact Gate.children_node.mpr ⟨b,rfl⟩⟩

namespace Proper
variable (p : G.Proper D)

/-- Expand only in the metatheory. The executable checker uses the
    Boolean tests for compatibility and well-founded dependencies. -/
noncomputable def form : I → Pattern rank (I → Prop) :=
  p.wf.fix (C := fun _ => Pattern rank (I → Prop)) fun i rec =>
    match h : G.view (G.Known D i) with
    | .input x => .hole x
    | .node f a => .node f (fun b => rec (a b) (view_dep h b))

theorem form_eq (i : I) :
    p.form i = (G.view (G.Known D i)).term p.form := by
  rw [form,WellFounded.fix_eq]
  split <;> rename_i h <;> exact congrArg (Gate.term p.form) h.symm

theorem same {i j : I} (h : G.Known D i j) : p.form i = p.form j := by
  rw [p.form_eq i,p.form_eq j,h.same]

theorem constructor {i : I} {f : S} {a : Fin (rank f) → I}
    (h : G.read i = .node f a) :
    p.form i = .node f (fun b => p.form (a b)) := by
  rw [p.form_eq]
  cases eq : G.view (G.Known D i) with
  | input =>
    exact ((view_input eq).2 ⟨⟨f,a⟩,i,G.reflexive D i,h⟩).elim
  | node g c =>
    obtain ⟨j,r,jg⟩ := view_node eq
    have e := p.label r h jg
    subst g
    rw [Gate.term]
    congr 1
    funext b
    exact p.same (r.symm.decompose jg h b)

theorem injective (i j : I) (eq : p.form i = p.form j) : G.Known D i j := by
  induction i using p.wf.induction generalizing j with
  | h i ih =>
    rw [p.form_eq i,p.form_eq j] at eq
    cases hi : G.view (G.Known D i) <;> cases hj : G.view (G.Known D j) <;>
      rw [hi,hj,Gate.term,Gate.term] at eq
    · have sameClass := (view_input hi).1.symm.trans
        ((Pattern.hole.inj eq).trans (view_input hj).1)
      rw [sameClass]
      exact G.reflexive D _
    · contradiction
    · contradiction
    · rename_i f a g c
      obtain ⟨k,r,hk⟩ := view_node hi
      obtain ⟨l,s,hl⟩ := view_node hj
      have label := (Pattern.node.inj eq).1
      subst g
      refine r.trans ((congruence hk hl ?_).trans s.symm)
      intro b
      exact ih (a b) (view_dep hi b) _ (congrFun (eq_of_heq (Pattern.node.inj eq).2) b)

end Proper
end JCA.DAG.Graph

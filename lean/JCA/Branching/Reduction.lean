import JCA.Branching.Slots

namespace JCA.Branching.Padding
open Pattern Binary Binary.Signature Binary.Problem

variable {S X G I H : Type} {r : S → Nat} (P : Padding r)
    {L : Layout (G ⊕ I)} {R : Problem L H} [DecidableEq I] (E : R.Index)

/-- Projection of a target pattern may forget a padding field. In this
    family every solution of a projected premise can be lifted, since the
    two consistency witnesses force the slot parameters to be distinct. -/
theorem lift_match {p : R.Var → Pattern r X} (h : P.Compatible E p)
    {row : Bool} {θ : X → T} (pre : Holds (E.D row) (fun v => (P.unpad.term (p v)).eval θ)) :
    ∃ ρ : X → Tree r, Holds (P.rows E.D row) (fun v => (p v).eval ρ) ∧
      ∀ x, P.unpad.tree (ρ x) = θ x := by
  obtain ⟨ω,sat⟩ := h row
  have ok := (h.solves row ω).mpr sat
  have projected := (h.projected row θ).mpr pre
  obtain ⟨ρ,next,eq⟩ := (h.rowDefs row).lift P.unpad ok projected
    (init := fun x => P.pad.tree (θ x)) (fun x => P.roundtrip_tree _)
  exact ⟨ρ,(h.solves row ρ).mp next,eq⟩

/-- The argument needs the form of the two premises only. The
    conclusions can be any binary equation systems on the same names. -/
theorem reflect_pattern {p : R.Var → Pattern r X} {C : Bool → Constraint arity R.Var}
    (h : Answers (P.rows E.D) (P.rows C) (inst p)) :
    Answers E.D C (inst fun v => P.unpad.term (p v)) := by
  have compatible : P.Compatible E p := by
    intro row
    obtain ⟨g,⟨ω,eq⟩,pre⟩ := (h row).1
    exact ⟨ω,by rwa [← funext eq]⟩
  intro row
  constructor
  · obtain ⟨ω,pre⟩ := compatible row
    exact ⟨_,⟨fun x => P.unpad.tree (ω x),fun v => (P.unpad.eval_term (p v) ω).symm⟩,
      P.project pre⟩
  · rintro g ⟨θ,eq⟩ pre
    rw [funext eq] at pre ⊢
    obtain ⟨ρ,next,fixed⟩ := P.lift_match E compatible pre
    have post := P.project (D := C row) ((h row).2 _ ⟨ρ,fun _ => rfl⟩ next)
    simpa only [← P.unpad.eval_term,funext fixed] using post

theorem reflect_iff (C : Bool → Constraint arity R.Var) :
    HasAnswer (P.rows E.D) (P.rows C) ↔ HasAnswer E.D C := by
  refine ⟨?_,P.forward⟩
  intro h
  obtain ⟨X,p,ok⟩ := (answers_are_patterns true E.variables.complete _ _).mp h
  exact (answers_are_patterns true E.variables.complete _ _).mpr
    ⟨X,_,P.reflect_pattern E ok⟩

/-- FSCD thm:two, last reduction step. Any signature containing a
    constant and a symbol of arity at least two suffices. -/
theorem reduction (base : Ground L) :
    HasAnswer (P.rows E.D) (P.rows E.C) ↔ ∃ env, R.Solves env :=
  (P.reflect_iff E E.C).trans (E.reduction base)

theorem one_equation (b : Bool) :
    (P.rows E.D b).length = 1 ∧ (P.rows E.C b).length = 1 := by
  rw [row_length,row_length]
  exact E.one_equation b

end JCA.Branching.Padding

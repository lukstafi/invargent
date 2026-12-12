import JCA.Branching.Bundle

namespace JCA.Branching.Padding
open Pattern Binary Binary.Signature Binary.Problem

variable {S X V G I H : Type} {r : S → Nat} (P : Padding r)
  {L : Layout (G ⊕ I)} {R : Problem L H} [DecidableEq I] (E : R.Index)

@[simp] theorem roundtrip_tree (t : T) : P.unpad.tree (P.pad.tree t) = t := by
  let p : Term Empty := lift t
  have first := P.pad.eval_term p Empty.elim
  have second := P.unpad.eval_term (P.pad.term p) (fun x => P.pad.tree (Empty.elim x))
  rw [first,roundtrip] at second
  simpa only [p,eval_lift] using second.symm

theorem project {D : Constraint arity V} {g : V → Tree r} (h : Holds (P.pad.translate D) g) :
    Holds D (fun x => P.unpad.tree (g x)) := by
  simpa only [roundtrip_D] using P.unpad.holds h

/-- The projected witness obeys the original binary row. -/
theorem raw_premise {g : R.Var → Tree r} {row : Bool}
    (h : Holds (P.rows E.D row) g) :
    E.plan.premise row (tupleOf (fun v => back (P.unpad.tree (g v)))) := by
  have solved := P.project (D := E.D row) h
  let θ := fun v => back (P.unpad.tree (g v))
  have read : Satisfies (E.reduce row).premise θ := by
    apply (holds_iff (E.reduce_single row).1 (θ := θ) (fun _ => one_back _)).mp
    simpa only [θ,ground_back] using solved
  exact (E.premise_iff E.plan row θ).mp ((bundle_iff _ _).mp read)

def Compatible (p : R.Var → Pattern r X) :=
  ∀ row, ∃ ω : X → Tree r, Holds (P.rows E.D row) (fun v => (p v).eval ω)

variable {P E} {p : R.Var → Pattern r X} (h : P.Compatible E p)

namespace Compatible

theorem bare (h : P.Compatible E p) (s : R.Slot) : ∃ x, p (.inr s) = .hole x := by
  obtain ⟨ω,pre⟩ := h (R.group s.owner)
  obtain ⟨ρ,other⟩ := h (!R.group s.owner)
  have a := (unpack_premise E P.pad P.pad_keeps _ _).mp pre s
  have b := (unpack_premise E P.pad P.pad_keeps _ _).mp other s
  simp only [P.checked_rhs E.plan _ s rfl] at a
  obtain ⟨l,t,eq⟩ := P.other_rhs E.plan (!R.group s.owner) s (by simp)
  rw [eq] at b
  cases e : p (.inr s) with
  | hole x => exact ⟨x,rfl⟩
  | node g args =>
    rw [e] at a b
    exact (P.alphabet.diff ((Tree.node.inj a).1.symm.trans (Tree.node.inj b).1)).elim

noncomputable def name (h : P.Compatible E p) (s : R.Slot) := (h.bare s).choose

theorem slot (h : P.Compatible E p) (s : R.Slot) : p (.inr s) = .hole (h.name s) :=
  (h.bare s).choose_spec

theorem unique (h : P.Compatible E p) {s t : R.Slot} (same : h.name s = h.name t) : s = t := by
  obtain ⟨ω,pre⟩ := h (!R.group s.owner)
  let g := fun v => (p v).eval ω
  let B := tupleOf (R := R) (fun v => back (P.unpad.tree (g v)))
  have eq : B.slot s = B.slot t := by
    change back (P.unpad.tree ((p (.inr s)).eval ω)) =
      back (P.unpad.tree ((p (.inr t)).eval ω))
    rw [h.slot,h.slot,same]
  have sat : E.plan.premise (!R.group s.owner) B := P.raw_premise E pre
  rw [sat s,sat t] at eq
  simp only [Plan.value,Bool.eq_not_self,if_false] at eq
  split at eq
  · exact (Slot.other_ne _ _ _ _ eq).elim
  · exact Slot.other_inj E.plan eq

noncomputable def rowDefs (h : P.Compatible E p) (row : Bool) : Definitions r R.Slot X where
  name := h.name
  unique := h.unique
  rhs s := (P.pad.term (rhs E.plan row s)).sub p
  depth ω x := (ω x).nodes
  decreases ω sat s _ occ := by
    rw [sat]
    exact ((P.rooted_rhs E.plan row s).sub p).shrinks occ ω

theorem solves (h : P.Compatible E p) (row : Bool) (ω : X → Tree r) :
    (h.rowDefs row).Solves ω ↔ Holds (P.rows E.D row) (fun v => (p v).eval ω) := by
  rw [rows,unpack_premise E _ P.pad_keeps]
  simp only [Definitions.Solves,rowDefs,h.slot,eval_sub,eval]

theorem projected (h : P.Compatible E p) (row : Bool) (θ : X → T) :
    (h.rowDefs row).Projected P.unpad θ ↔
      Holds (E.D row) (fun v => (P.unpad.term (p v)).eval θ) := by
  rw [source_premise]
  simp only [Definitions.Projected,rowDefs,h.slot,← P.unpad.sub_term,roundtrip,eval_sub]
  rfl

end Compatible
end JCA.Branching.Padding

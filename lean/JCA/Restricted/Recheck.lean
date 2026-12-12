import JCA.Restricted.Flexible

namespace JCA.Restricted.Spare
open Binary Binary.Problem Binary.Signature Pattern Branching

variable {G I H X S : Type} {L : Layout (G ⊕ I)} {R : Problem L H} {r : S → Nat}
  [DecidableEq I] {P : Padding r} {E : R.Index} {Q : R.Var → Pattern r X}

theorem count (t : T) : nodes (back t) = t.nodes := by
  induction t with
  | node s args ih =>
    cases s
    · rfl
    · rw [back,nodes,Tree.nodes,ih,ih]
      simp [arity,List.ofFn_succ]

theorem keep {F : Frames r arity} (k : F.Keeps) {x : X} {p : Pattern r X}
    (h : occurs x p) : occurs x (F.term p) := by
  induction p with
  | hole => exact h
  | node s args ih =>
    obtain ⟨i,h⟩ := h
    rw [Frames.term,Pattern.occurs_sub]
    exact ⟨i,k s i,ih i h⟩

theorem independent (binary : r P.f = 2) (ok : P.Compatible E Q) (x : H) (s : R.Slot) :
    ¬ occurs (ok.name s) (Q (.inl (.inl x))) := by
  intro h
  obtain ⟨ω,pre⟩ := ok (!R.group s.owner)
  let B := tupleOf (R := R) (fun v => back (P.unpad.tree ((Q v).eval ω)))
  have sat : E.plan.premise (!R.group s.owner) B := P.raw_premise E pre
  have lt := protected_smaller E.plan (A := B) (s := s) (c := .inl x) trivial
  have eq := sat s
  simp only [Plan.value,Bool.eq_not_self,if_false] at eq
  rw [← eq] at lt
  change nodes (back (P.unpad.tree ((Q (.inl (.inl x))).eval ω))) <
    nodes (back (P.unpad.tree ((Q (.inr s)).eval ω))) at lt
  rw [count,count,ok.slot,eval] at lt
  have le := occurs_size (keep (P.unpad_keeps binary) h) (fun y => P.unpad.tree (ω y))
  rw [P.unpad.eval_term] at le
  exact Nat.not_le_of_gt lt le

/-- Both cases can be opened at any substitution without changing any
    data coordinate. This applies also to noncanonical schemes. -/
theorem recheck (binary : r P.f = 2) (ok : P.Compatible E Q)
    (θ : X → Tree r) (i : Bool) :
    ∃ ρ, Holds (P.rows E.D i) (fun v => (Q v).eval ρ) ∧
      ∀ x, (Q (.inl (.inl x))).eval ρ = (Q (.inl (.inl x))).eval θ := by
  obtain ⟨ω,h⟩ := ok i
  let d := ok.rowDefs i
  have sat : d.Solves ω := (ok.solves i ω).mpr h
  let ρ := fun x => d.run θ (d.depth ω x + 1) x
  have solved : d.Solves ρ := by
    intro s
    unfold ρ
    rw [Definitions.run,d.rule_name]
    apply congr_eval
    intro x occ
    exact d.stable sat θ _ x (d.lower sat occ) _ (Nat.lt_succ_self _)
  refine ⟨ρ,(ok.solves i ρ).mp solved,?_⟩
  intro x
  apply congr_eval
  intro y occ
  unfold ρ
  rw [Definitions.run]
  split
  · rfl
  · rename_i s r
    rw [← d.name_rule r] at occ
    exact (independent binary ok x s occ).elim

end JCA.Restricted.Spare

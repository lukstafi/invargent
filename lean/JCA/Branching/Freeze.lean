import JCA.Branching.Lift

namespace JCA.Branching.Definitions
open Pattern
variable {S X I V : Type} {r : S → Nat} (D : Definitions r I X)

def Outside (ω θ : X → Tree r) := ∀ x, D.rule x = none → ω x = θ x

/-- Every assignment to the unbound parameters has an extension that
    satisfies the row. A witness supplies the evaluation order only. -/
theorem extend {ω : X → Tree r} (sat : D.Solves ω) (ξ : X → Tree r) :
    ∃ θ, D.Solves θ ∧ D.Outside θ ξ := by
  refine ⟨fun x => D.run ξ ((ω x).nodes + 1) x,?_,?_⟩
  · intro i
    dsimp only
    rw [run,D.rule_name]
    apply congr_eval
    intro x occ
    exact D.stable sat ξ _ x (Nat.le_of_lt (D.lower sat occ)) _ (Nat.le_succ _)
  · intro x free
    simp only [run,free]

theorem agree {ω θ : X → Tree r} (one : D.Solves ω) (two : D.Solves θ)
    (same : D.Outside ω θ) : ω = θ := by
  have bounded (n : Nat) (x : X) (small : (ω x).nodes < n) : ω x = θ x := by
    induction n generalizing x with
    | zero => omega
    | succ n ih =>
      cases rule : D.rule x with
      | none => exact same _ rule
      | some i =>
        rw [← D.name_rule rule,one,two]
        apply congr_eval
        intro y occ
        have lt := D.lower one occ
        rw [D.name_rule rule] at lt
        exact ih _ (by omega)
  funext x
  exact bounded _ x (Nat.lt_succ_self _)

noncomputable def freeze (ω : X → Tree r) (x : X) : Pattern r X :=
  match D.rule x with
  | none => Pattern.lift (ω x)
  | some _ => .hole x

theorem freeze_eq {θ ω : X → Tree r} (same : D.Outside θ ω) :
    (fun x => (D.freeze ω x).eval θ) = θ := by
  funext x
  unfold freeze
  split
  · rename_i eq; rw [eval_lift, same x eq]
  · rfl

theorem freeze_iff (p : V → Pattern r X) (ω : X → Tree r) (g : V → Tree r) :
    inst (fun v => (p v).sub (D.freeze ω)) g ↔
      ∃ θ, D.Outside θ ω ∧ ∀ v, g v = (p v).eval θ := by
  constructor
  · rintro ⟨θ,eq⟩
    refine ⟨fun x => (D.freeze ω x).eval θ,?_,?_⟩
    · intro x free; simp [freeze,free]
    · intro v; rw [eq v,eval_sub]
  · rintro ⟨θ,outside,eq⟩
    exact ⟨θ,fun v => by simp only [eval_sub,D.freeze_eq outside,eq]⟩

end JCA.Branching.Definitions

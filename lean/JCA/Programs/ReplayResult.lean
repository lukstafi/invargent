import JCA.Programs.Correspondence
import JCA.Branching.Slots

namespace JCA.Programs
open Branching Binary Binary.Signature Pattern

namespace Program
variable {X G I H B : Type} {L : Layout (G ⊕ I)} {R : Problem L H}
    [DecidableEq I] (P : Program arity X) (E : R.Index)

/-- In one satisfying instance, the substitution can avoid R
    simultaneously at all parameters, including unused parameters. -/
theorem avoid_result {Q : R.Var → P.Term B} (ok : P.padding.Compatible E Q) (i : Bool) :
    ∃ θ, Holds (P.padding.rows E.D i) (fun x => (Q x).eval θ) ∧ ∀ y, θ y ≠ P.R := by
  let d := ok.rowDefs i
  obtain ⟨ω,h⟩ := ok i
  have sat : d.Solves ω := (ok.solves i ω).mpr h
  let init : B → P.Ty := fun _ => P.arrow P.R P.R
  let θ := fun x => d.run init (d.depth ω x + 1) x
  have solved : d.Solves θ := by
    intro s
    unfold θ
    rw [Definitions.run,d.rule_name]
    apply congr_eval
    intro x occ
    exact d.stable sat init _ x (d.lower sat occ) _ (Nat.lt_succ_self _)
  refine ⟨θ,(ok.solves i θ).mp solved,?_⟩
  intro x eq
  cases rule : d.rule x with
  | none =>
    unfold θ at eq
    rw [Definitions.run,rule] at eq
    cases (Tree.node.inj eq).1
  | some s =>
    rw [← d.name_rule rule,solved] at eq
    change ((P.padding.pad.term (Branching.rhs E.plan i s)).sub Q).eval θ = _ at eq
    rw [eval_sub] at eq
    by_cases same : R.group s.owner = i
    · rw [P.padding.checked_rhs E.plan i s same] at eq
      cases (Tree.node.inj eq).1
    · obtain ⟨l,t,e⟩ := P.padding.other_rhs E.plan i s same
      rw [e] at eq
      cases (Tree.node.inj eq).1

/-- In the hard family, *all* live schemes return R globally. -/
theorem must_return {Q : R.Var → P.Term B} (ok : P.padding.Compatible E Q)
    {t : P.Term B} (ret : ∀ θ i, Holds (P.padding.rows E.D i) (fun x => (Q x).eval θ) →
      t.eval θ = P.R) : t = P.result := by
  obtain ⟨θ,h,avoid⟩ := P.avoid_result E ok false
  have eq := ret θ false h
  cases t with
  | hole x => exact (avoid x eq).elim
  | node s args =>
    have head := (Tree.node.inj eq).1
    subst s
    rw [Program.result]
    congr 1; funext j; exact nomatch j

end Program
end JCA.Programs

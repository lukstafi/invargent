import JCA.Programs.Scheme
import JCA.Chains.Controls
import JCA.Branching.Bundle

namespace JCA.Programs.Core
open InvarGenT

variable {S X H : Type} {r : S → Nat} (P : Program r X) (symbols : Roster S)

theorem accepted_iff (Γ : Env) (inv : Invariant) (p : P.Term H) :
    (∀ θ, Formula.Accepted Formula.Valid
        (gen inv false Γ (expr P symbols) (encode P symbols (p.eval θ)))) ↔
      Sound P symbols Γ inv p := by
  constructor
  · intro ok θ
    apply checked_expression _ (ok θ)
    intro q f h
    exact fun both => both.2 (h both.1)
  · intro typed θ
    refine ⟨_,.refl _,?_⟩
    rw [Formula.split_iff]
    exact fun _ => (gen_iff ..).mpr (typed θ)

namespace Controls
open Chains.Controls
variable (Γ : Env) (inv : Invariant)

noncomputable def entry (rule : Bool) :=
  declarations ((conflict rule).index false)

/-- Both unary tests require x to equal a distinct constant. -/
theorem fails :
    ¬ Inhabits (entry false).program binary Γ inv := by
  rw [typing binary (entry false).compiles, (entry false).compiles.binary]
  exact rejected

/-- Add the equation between those constants to just the first test. -/
theorem passes :
    Inhabits (entry true).program binary Γ inv := by
  rw [typing binary (entry true).compiles, (entry true).compiles.binary]
  exact accepted

/-- When no constructor opens, even the result is unconstrained. -/
theorem avoid_cases {P : Program Binary.Signature.arity X}
    {D C : Bool → Constraint Binary.Signature.arity X} (A : Compiles P D C)
    (g : P.Indices) (avoid : ∀ i, ¬ Holds (P.embed D i) g) (t : P.Ty) :
    Typed inv false Γ (expr P binary) (encode P binary (P.arrow (P.T g) t)) ∧
    ∀ i Δ, ¬ (pat P binary i).Binds (encode P binary (P.T g)) Δ := by
  constructor
  · apply (typed_iff _ _ _ _ _ _).mpr
    exact fun i b eq => (avoid i ((A.guard i g).mpr ⟨b,eq.symm⟩)).elim
  · intro i Δ binding
    obtain ⟨b,eq,_⟩ := (binds _ _ _ _ _).mp binding
    exact avoid i ((A.guard i g).mpr ⟨b,eq.symm⟩)

open Branching
variable {G I Z : Type} {L : Binary.Layout (G ⊕ I)}
    {R : Binary.Problem L Z} [DecidableEq I] (E : R.Index)

/-- Give every input index the result type R. Every slot is then
    headed by a new symbol where the premise requires an old one. -/
theorem impossible (j : I) (P : Program Binary.Signature.arity R.Var) (i : Bool) :
    ¬ Holds (P.embed E.D i) (fun _ => P.R) := by
  intro pre
  let s : R.Slot := ⟨j,.last,false⟩
  unfold Program.embed at pre
  rw [P.old_symbols] at pre
  have fixed := (unpack_premise E P.padding.pad P.padding.pad_keeps _ i).mp pre s
  by_cases same : R.group s.owner = i
  · rw [P.padding.checked_rhs E.plan i s same] at fixed
    cases (Tree.node.inj fixed).1
  · obtain ⟨l,t,eq⟩ := P.padding.other_rhs E.plan i s same
    rw [eq] at fixed
    cases (Tree.node.inj fixed).1

/-- Dropping liveness gives a type at *every* result type for the
    generated match, even when the source constraints are inconsistent. -/
theorem vacuous (j : I) :
    let P := (declarations E).program
    ∀ t : P.Ty,
      Typed inv false Γ (expr P binary)
        (encode P binary (P.arrow (P.T (fun _ => P.R)) t)) ∧
      ∀ i Δ, ¬ (pat P binary i).Binds (encode P binary (P.T (fun _ => P.R))) Δ :=
  fun t => avoid_cases Γ inv (declarations E).compiles _ (impossible E j _) t

end Controls
end JCA.Programs.Core

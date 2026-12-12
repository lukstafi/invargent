import InvarGenT.Invariants.Premises

namespace InvarGenT.Invariants
open Formula

variable {inv : Invariant} {Γ : Env} {e : Expr} {t : Ty} {c : Bool}

/-- A typing that made no use of argument invariants also works when
    they are available. Local recursive right-hand sides have their own
    flags. Ordinary let bodies inherit the flag of the whole expression. -/
theorem promote (typed : Typed inv c Γ e t) : Typed inv true Γ e t := by
  induction e generalizing c Γ t with
  | var => cases typed with | var h => exact .var h
  | lit => cases typed; exact .lit _
  | add => cases typed with | add l r => exact .add l r
  | scale => cases typed with | scale k h => exact .scale _ h
  | ctor => cases typed with | ctor a b g h => exact .ctor a b g h
  | app => cases typed with | app f x => exact .app f x
  | abs _ _ _ _ _ _ _ ih =>
    cases typed with
    | abs arms =>
      apply Judgment.abs
      intro i
      cases arms i with
      | arm fit check =>
        refine .arm fit fun Δ bind facts => ?_
        cases check Δ bind (fun _ => facts rfl) with
        | guards a b l r go => exact .guards a b l r fun passed => ih i (go passed)
  | reject => cases typed
  | assertLe => cases typed with | assertLe l r le h => exact .assertLe l r le h
  | assertEq => cases typed with | assertEq l r h => exact .assertEq l r h
  | letIn _ _ _ _ ih =>
    cases typed with
    | letIn h arm =>
      cases arm with
      | arm fit check =>
        refine .letIn h (.arm fit fun Δ bind facts => ?_)
        cases check Δ bind facts with
        | guards a b l r go => exact .guards a b l r fun passed => ih (go passed)
  | letRec _ _ _ _ _ ih =>
    cases typed with
    | letRec value defn alive rest => exact .letRec value defn alive (ih rest)

/-- Keep the annotation while following literal arrows down the spine of
    a definition. An ordinary let passes it to its body. All other contexts
    use the plain generator, including guards and the let right-hand side. -/
def onArrows (inv : Invariant) (ρ : Val) (Γ : Env) : Expr → Annotation → Formula
  | .abs p _ l r body, .arr a b =>
    .each fun i => clauseGoal inv true Γ (p i)
      (fun j Δ => gen inv false Δ (l i j))
      (fun j Δ => gen inv false Δ (r i j))
      (body i) (fun Δ _ => onArrows inv ρ Δ (body i) b)
      (a.eval ρ) (b.eval ρ)
  | .letIn p rhs body, a =>
    .ex fun u => .both (gen inv false Γ rhs u)
      (clauseGoal inv false Γ p Fin.elim0 Fin.elim0 body
        (fun Δ _ => onArrows inv ρ Δ body a) u (a.eval ρ))
  | e, a => gen inv false Γ e (a.eval ρ)

private theorem arm_typed {p : Pat} {s : Ty} {m : Nat} {l r : Fin m → Expr}
    {left right : Fin m → Env → Ty → Formula} {body : Env → Ty → Formula}
    (hl : ∀ j Δ u, (left j Δ u).Holds → Typed inv false Δ (l j) u)
    (hr : ∀ j Δ u, (right j Δ u).Holds → Typed inv false Δ (r j) u)
    (hb : ∀ Δ, (body Δ t).Holds → Typed inv true Δ e t)
    (h : (clauseGoal inv c Γ p left right e body s t).Holds) :
    Clause inv c true Γ p l r e s t := by
  simp only [clauseGoal, Holds, fitGoal_iff, Pat.up_iff, holds_each] at h
  refine .arm h.1 fun Δ bind facts => ?_
  obtain ⟨a,b,x,y,rest⟩ := h.2 Δ ⟨bind,facts⟩
  exact .guards a b (fun j => hl j _ _ (x j)) (fun j => hr j _ _ (y j))
    fun pass => hb _ (rest pass)

theorem onArrows_typed {ρ : Val} {a : Annotation}
    (ok : (onArrows inv ρ Γ e a).Holds) : Typed inv true Γ e (a.eval ρ) := by
  induction e generalizing Γ a with
  | abs p m l r body _ _ ih =>
    cases a with
    | arr a b =>
      simp only [onArrows, holds_each] at ok
      apply Judgment.abs
      intro i
      exact arm_typed (fun _ _ _ => (gen_iff ..).mp) (fun _ _ _ => (gen_iff ..).mp)
        (fun _ => ih i) (ok i)
    | _ => exact promote ((gen_iff ..).mp ok)
  | letIn p rhs body _ ih =>
    rw [onArrows, Holds] at ok
    obtain ⟨u, left, right⟩ := ok
    exact .letIn ((gen_iff ..).mp left) (arm_typed (fun j => Fin.elim0 j)
      (fun j => Fin.elim0 j) (fun _ => ih) right)
  | _ => exact promote ((gen_iff ..).mp ok)

def checkDef (inv : Invariant) (chain : Bool) (ρ : Val) (Γ : Env)
    (e : Expr) (a : Annotation) : Formula :=
  if chain then onArrows inv ρ Γ e a else gen inv false Γ e (a.eval ρ)

theorem checkDef_typed {ρ : Val} {a : Annotation} (ok : (checkDef inv c ρ Γ e a).Holds) :
    Typed inv true Γ e (a.eval ρ) := by
  cases c
  · exact promote ((gen_iff ..).mp ok)
  · exact onArrows_typed ok

open Runtime

/-- A negative arm whose pattern admits an actual value cannot survive
    checking under the stronger test. Its scheme may quantify over any
    number of parameters and its choice of witnesses may be nested. -/
theorem no_hidden_reject {V : Type} {heap : Heap V} {ext : External}
    {declared : Ctor → Prop} {facts : Nat → Invariant} {r : Nat}
    {C : Scope} {s : Spec} {ρ τ w u : Val} {v : V} {vs : Locals V}
    {n : Nat} {p : Fin n → Pat} {m : Fin n → Nat}
    {l q : (i : Fin n) → Fin (m i) → Expr} {body : Fin n → Expr}
    {a b : Annotation} {env : Val → Env}
    (ty : s.type = .arr a b) (ok : C.guardAware s = true)
    (coverage : Covered heap declared) (rounds : Rounds (Rule declared) facts)
    (admits : s.admits (C.enter s ρ w u))
    (value : Has (facts r) ext heap v (a.eval (C.enter s ρ w u)))
    (i : Fin n) (matched : Matches heap (p i) v vs)
    (unguarded : m i = 0) (negative : body i = .reject)
    (h : C.Varies ρ τ)
    (accepted : ∃ z, ∀ j, s.admits (C.enter s τ z j) →
      (checkDef (facts r) c (C.enter s τ z j) (env z) (.abs p m l q body) s.type).Holds) :
    False := by
  have path : Domain s.type 0 a := ty.symm ▸ Domain.first a b
  suffices impossible : ∃ z, ∀ j Δ, s.admits (C.enter s τ z j) →
      Premise (facts r) (p i) a (C.enter s τ z j) Δ → False by
    obtain ⟨_,_,_,absurd⟩ := Scope.cannot_hide ok path coverage rounds admits value matched h
      (goal := fun _ _ _ => False) impossible
    exact absurd
  obtain ⟨z,check⟩ := accepted
  refine ⟨z, fun j Δ instanceOk prem => ?_⟩
  have typed := checkDef_typed (check j instanceOk)
  rw [ty, Annotation.eval] at typed
  cases typed with
  | abs arms =>
    cases arms i with
    | arm _ arm =>
      cases arm Δ ((Pat.up_iff ..).mp prem.1) prem.2 with
      | guards _ _ _ _ go =>
        have bad := go fun k => by have := k.isLt; omega
        rw [negative] at bad
        cases bad

end InvarGenT.Invariants

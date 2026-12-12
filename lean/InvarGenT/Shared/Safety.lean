import InvarGenT.Shared.Opening

namespace InvarGenT.Runtime.Shared

/-- An additional rule for sequences of bindings. Right-hand sides
    keep their original typing derivations. -/
inductive Derives (inv : Invariant) : Env → Expr → Ty → Prop where
  | base {Γ c e t} : Typed inv c Γ e t → Derives inv Γ e t
  | openAll {Γ p a e t} (view : Views inv Γ p a) :
      (∀ Δ, view.Joint Δ → Derives inv (Γ.extend Δ) e t) →
      Derives inv Γ (.letIn p a e) t
  | recursive {Γ x σ a e t} :
      Expr.RecValue (some x) a →
      (∀ u, σ u → Typed inv true (Γ.push x σ) a u) → (∃ u, σ u) →
      Derives inv (Γ.push x σ) e t → Derives inv Γ (.letRec x σ a e) t

variable {V : Type} {heap : Heap V} {inv : Invariant} {ext : External} {calls : Calls V}
    {ρ : Store V} {Γ : Env} {e : Expr} {t : Ty}

theorem preserves (accurate : Accurate inv ext heap) (prims : Contract inv ext heap calls)
    (env : Models (Has inv ext heap) ρ Γ) (deriv : Derives inv Γ e t)
    {v} (run : Eval heap calls ρ e v) : Has inv ext heap v t := by
  induction deriv generalizing ρ v with
  | base typed => exact run.preserves accurate prims env typed
  | openAll view _ ih =>
    cases run with
    | letIn ev hit body =>
      obtain ⟨Δ,joint,model⟩ := view.openAll accurate prims env ev hit
      exact ih Δ joint model body
  | recursive safe typed _ _ ih =>
    cases run with
    | letRec built body =>
      exact ih (env.push (recursive_allocation env safe built typed)) body

def CanRun (inv : Invariant) (ext : External) (heap : Heap V) (ρ : Store V) (e : Expr) :=
  ∃ Γ t, Models (Has inv ext heap) ρ Γ ∧ Derives inv Γ e t

theorem step (accurate : Accurate inv ext heap) (prims : Contract inv ext heap calls)
    (start : CanRun inv ext heap ρ e) {δ f} (s : Visit heap calls ρ e δ f) :
    CanRun inv ext heap δ f := by
  obtain ⟨Γ,t,env,d⟩ := start
  cases d with
  | base typed =>
    obtain ⟨_,_,_,model,proof⟩ := s.ready accurate prims ⟨_,_,_,env,typed⟩
    exact ⟨_,_,model,.base proof⟩
  | openAll view tail =>
    cases s with
    | direct d =>
      cases d
      exact ⟨_,_,env,.base (view.derivation view.first)⟩
    | opening ev hit =>
      obtain ⟨Δ,joint,model⟩ := view.openAll accurate prims env ev hit
      exact ⟨_,_,model,tail Δ joint⟩
  | recursive safe typed _ tail =>
    cases s with
    | direct d => cases d
    | recBody built =>
      exact ⟨_,_,env.push (recursive_allocation env safe built typed),tail⟩

theorem safe (accurate : Accurate inv ext heap) (prims : Contract inv ext heap calls)
    (env : Models (Has inv ext heap) ρ Γ) (deriv : Derives inv Γ e t)
    {δ f} (path : Reaches heap calls ρ e δ f) : ¬ Failure ext inv heap calls δ f := by
  have finish : CanRun inv ext heap δ f := by
    induction path with
    | here => exact ⟨_,_,env,deriv⟩
    | next _ s ih => exact step accurate prims ih s
  obtain ⟨_,_,model,d⟩ := finish
  cases d with
  | base typed => exact Runtime.safety accurate prims ⟨_,_,_,model,typed⟩ .here
  | openAll | recursive => intro bad; cases bad

end InvarGenT.Runtime.Shared

namespace InvarGenT.Runtime.Shared

/-- Providing additional facts at a function argument never invalidates
    an existing proof. The expression still has to be checked at the
    same type under every opening. -/
theorem promote {inv mode c Γ e t} (h : Judgment inv mode c Γ e t) :
    ∀ d, (c = true → d = true) → Judgment inv mode d Γ e t := by
  induction h using Judgment.rec
    (motive_2 := fun m a b Γ p _ l r e s t _ => ∀ x y, (a = true → x = true) →
      (b = true → y = true) → Branch inv m x y Γ p l r e s t)
    (motive_3 := fun m c Γ _ l r e t _ => ∀ d,
      (c = true → d = true) → GuardChecks inv m d Γ l r e t) with
  | var h => exact fun _ _ => .var h
  | lit n => exact fun _ _ => .lit n
  | add i j => exact fun _ _ => .add i j
  | scale k i => exact fun _ _ => .scale k i
  | ctor a b guard i => exact fun _ _ => .ctor a b guard i
  | app i j => exact fun _ _ => .app i j
  | abs _ ih => exact fun d proof => .abs fun i => ih i d d proof proof
  | assertLe i j le k => exact fun _ _ => .assertLe i j le k
  | assertEq i j k => exact fun _ _ => .assertEq i j k
  | letIn i _ _ j => exact fun d proof => .letIn i (j false d id proof)
  | shared first types checks fit numeric _ _ ih =>
    exact fun d proof => .shared first types checks fit numeric (fun Δ h => ih Δ h d proof)
  | letRec safe body sat _ _ ih =>
    exact fun d proof => .letRec safe body sat (ih d proof)
  | arm fit _ ih _ _ a b =>
    exact .arm fit fun Δ binds facts =>
      ih Δ binds (fun eq => facts (a eq)) _ b
  | guards a b l r _ _ _ ih d proof =>
    exact .guards a b l r (fun g => ih g d proof)

/-- Proofs for sequences of bindings also work under function bodies
    in the general system. -/
theorem Derives.judgment {inv Γ e t} (d : Derives inv Γ e t) :
    ∃ c, Judgment inv .shared c Γ e t := by
  induction d with
  | base h => exact ⟨_,Typed.shared h⟩
  | openAll v _ ih =>
    refine ⟨true, .shared v.first v.type (fun i => Typed.shared (v.derivation i))
      v.fits v.numeric ?_⟩
    intro Δ common
    obtain ⟨c,body⟩ := ih Δ common
    exact promote body true (fun _ => rfl)
  | recursive safe typed sat _ ih =>
    obtain ⟨c,body⟩ := ih
    exact ⟨c,.letRec safe (fun u h => Typed.shared (typed u h)) sat body⟩

end InvarGenT.Runtime.Shared

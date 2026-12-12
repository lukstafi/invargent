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

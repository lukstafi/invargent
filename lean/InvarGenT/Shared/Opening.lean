import InvarGenT.Safety

namespace InvarGenT.Runtime.Shared

variable {V : Type} {heap : Heap V} {inv : Invariant} {ext : External}

/-- The same right-hand side has each of a nonempty family of types.
    Only one expression executes. Each observation constrains the same
    pattern bindings. -/
structure Views (inv : Invariant) (Γ : Env) (p : Pat) (a : Expr) where
  I : Type
  first : I
  type : I → Ty
  derivation : ∀ i, Typed inv false Γ a (type i)
  fits : ∀ i, p.Fits (type i)
  numeric : ∀ i Δ, p.Binds (type i) Δ → Numeric Δ

namespace Views
variable {Γ : Env} {p : Pat} {a : Expr} (view : Views inv Γ p a)

def Joint (Δ : Bindings) := ∀ i, p.Binds (view.type i) Δ

theorem openAll {calls : Calls V} {ρ v vs}
    (accurate : Accurate inv ext heap) (prims : Contract inv ext heap calls)
    (env : Models (Has inv ext heap) ρ Γ)
    (run : Eval heap calls ρ a v) (hit : Matches heap p v vs) :
    ∃ Δ, view.Joint Δ ∧ Models (Has inv ext heap) (ρ.extend vs) (Γ.extend Δ) := by
  obtain ⟨Δ,common,aligned⟩ := hit.common view.first
    (fun i => run.preserves accurate prims env (view.derivation i)) view.numeric
  exact ⟨Δ,common,aligned.models env⟩

end Views
end InvarGenT.Runtime.Shared

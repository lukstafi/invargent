import InvarGenT.Safety

namespace InvarGenT.Runtime.Shared

/-- Each exposed variable has an integer type. Its index can be read
    back from the object that the pattern bound. -/
def Numeric (Δ : Bindings) := ∀ e ∈ Δ, ∃ n, e.2 = .int n

variable {V : Type} {heap : Heap V} {inv : Invariant} {ext : External}

theorem same_bindings {vs : Locals V} {Δ Θ : Bindings}
    (a : Aligned (Has inv ext heap) vs Δ) (b : Aligned (Has inv ext heap) vs Θ)
    (l : Numeric Δ) (r : Numeric Θ) : Δ = Θ := by
  induction a generalizing Θ with
  | nil => cases b; rfl
  | @cons x v t vs Δ here _ ih =>
    cases b with
    | @cons _ _ u _ Θ there rest =>
      obtain ⟨i,ti⟩ := l _ (.head _)
      obtain ⟨j,uj⟩ := r _ (.head _)
      change t = .int i at ti
      change u = .int j at uj
      subst t u
      have eq := here.read there.integer
      rw [eq,ih rest (fun e h => l e (.tail _ h)) (fun e h => r e (.tail _ h))]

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
  have one (i : view.I) := hit.typed (run.preserves accurate prims env (view.derivation i))
  obtain ⟨Δ,bind,aligned⟩ := one view.first
  refine ⟨Δ,?_,aligned.models env⟩
  intro i
  obtain ⟨Θ,other,also⟩ := one i
  rwa [same_bindings aligned also (view.numeric _ _ bind) (view.numeric _ _ other)]

end Views
end InvarGenT.Runtime.Shared

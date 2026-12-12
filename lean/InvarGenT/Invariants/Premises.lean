import InvarGenT.Invariants.Scope
import InvarGenT.Match

namespace InvarGenT.Invariants
open Runtime

/-- A domain reached by walking down the arrows written in the scheme.
    A type variable may denote an arrow but stops this walk. -/
inductive Domain : Annotation → Nat → Annotation → Prop where
  | first (a b) : Domain (.arr a b) 0 a
  | later {b n t} (a) : Domain b n t → Domain (.arr a b) (n+1) t

theorem Domain.support {a t : Annotation} {n} (path : Domain a n t) {x : Var}
    (mem : x ∈ t.fv) : x ∈ a.fv := by
  induction path with
  | first => exact List.mem_append_left _ mem
  | later _ _ ih => exact List.mem_append_right _ (ih mem)

def Premise (inv : Invariant) (p : Pat) (t : Annotation) (ρ : Val) (Δ : Bindings) :=
  p.up (t.eval ρ) Δ ∧ Facts inv true (t.eval ρ) Δ

namespace Scope

variable {C : Scope} {s : Spec} {ρ τ : Val} {n : Nat} {t : Annotation}

theorem stable_domain (ok : C.allow s = true) (path : Domain s.type n t)
    (h : C.Varies ρ τ) (w z u : Val) :
    t.eval (C.enter s ρ w u) = t.eval (C.enter s τ z u) := by
  have all := (h.inside s w z u).agree (xs := s.type.fv) ok
  exact t.stable (fun x mem => all x (path.support mem))

/-- Fix the generalized parameters. Vary all the witnesses, including
    witnesses from enclosing definitions. The very same bindings satisfy
    the argument and pattern premises before and after the change. -/
theorem stable_premise (ok : C.allow s = true) (path : Domain s.type n t)
    (h : C.Varies ρ τ) (inv : Invariant) (p : Pat) (w z u : Val) (Δ : Bindings) :
    Premise inv p t (C.enter s ρ w u) Δ ↔ Premise inv p t (C.enter s τ z u) Δ := by
  unfold Premise
  rw [stable_domain ok path h w z u]

variable {V : Type} {heap : Heap V} {ext : External}
  {declared : Ctor → Prop} {facts : Nat → Invariant} {r : Nat}
  {v : V} {vs : Locals V} {p : Pat} {w u : Val}

/-- A successful match supplies one set of binding types for every choice
    the solver could make. The argument may be a cyclic heap value. -/
theorem actual_premise (ok : C.allow s = true) (path : Domain s.type n t)
    (coverage : Covered heap declared) (rounds : Rounds (Rule declared) facts)
    (value : Has (facts r) ext heap v (t.eval (C.enter s ρ w u)))
    (matched : Matches heap p v vs) :
    ∃ Δ, Aligned (Has (facts r) ext heap) vs Δ ∧
      ∀ τ z, C.Varies ρ τ → Premise (facts r) p t (C.enter s τ z u) Δ := by
  obtain ⟨Δ, binds, aligned⟩ := matched.typed value
  have valid : Accurate (facts r) ext heap := accurate_round coverage rounds r
  refine ⟨Δ, aligned, fun τ z h => (stable_premise ok path h _ _ w z u Δ).mp ?_⟩
  refine ⟨(Pat.up_iff ..).mpr binds, fun _ => ⟨valid _ _ value, ?_⟩⟩
  intro entry mem
  obtain ⟨_, hv⟩ := aligned.all entry mem
  exact valid _ _ hv

/-- If the scheme guard is stable too, an obligation cannot evade an
    actual argument by choosing a witness. The conclusion can still
    depend on the choice, which must be made before seeing u and Δ. -/
theorem cannot_hide (ok : C.guardAware s = true) (path : Domain s.type n t)
    (coverage : Covered heap declared) (rounds : Rounds (Rule declared) facts)
    (admits : s.admits (C.enter s ρ w u))
    (value : Has (facts r) ext heap v (t.eval (C.enter s ρ w u)))
    (matched : Matches heap p v vs) (h : C.Varies ρ τ)
    {goal : Val → Val → Bindings → Prop}
    (obligation : ∃ z, ∀ a Δ, s.admits (C.enter s τ z a) →
       Premise (facts r) p t (C.enter s τ z a) Δ → goal z a Δ) :
    ∃ z Δ, Aligned (Has (facts r) ext heap) vs Δ ∧ goal z u Δ := by
  obtain ⟨Δ, aligned, all⟩ :=
    actual_premise (guardAware_allow ok) path coverage rounds value matched
  obtain ⟨z, proof⟩ := obligation
  exact ⟨z, Δ, aligned, proof u Δ ((stable_guard ok h w z u).mp admits) (all τ z h)⟩

end Scope
end InvarGenT.Invariants

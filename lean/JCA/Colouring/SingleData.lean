import JCA.Colouring.SingleSolve

/- Any coordinates before the visible input carry ground data.
   At a free variable, taking a forced value or a ground default
   preserves every existing groundness requirement. -/
namespace JCA.Colouring.Single
open Pattern
variable {S X R : Type} {rank : S → Nat} {n : Nat}

def Closed (p : Pattern rank X) := ∀ x, ¬ occurs x p

theorem closed_lift (t : Tree rank) : Closed (lift (X := X) t) := no_lift t

theorem closed_sub {p : Pattern rank X} (h : Closed p) (σ : X → Pattern rank X) :
    p.sub σ = p := (congr_sub (τ := hole) p (fun x hx => (h x hx).elim)).trans (sub_id _)

theorem closed_mono {β γ : X → Pattern rank R} (h : ∀ x, γ x = β x ∨ Closed (γ x))
    (p : Mixed rank X R) (old : Closed (fill β p)) : Closed (fill γ p) := by
  intro y hy
  obtain ⟨z,hz,k⟩ := (occurs_sub p _ _).mp hy
  apply old y
  refine (occurs_sub p _ _).mpr ⟨z,hz,?_⟩
  cases z with
  | inr r => exact k
  | inl x =>
    rcases h x with eq | free
    · change occurs y (γ x) at k
      rw [eq] at k
      exact k
    · exact (free y k).elim

def Data (u : Fin n) (β : Bodies rank n) := ∀ j, j < u → Closed (β j)

variable [DecidableEq S]

theorem computed_data (base : Tree rank) {G : Term rank n} {E : Constraint rank (Name n)}
    {ν : Subst rank n} (mgu : MGU E ν) {β : Bodies rank n} (sol : Solves G E β)
    {u : Fin n} (early : Data u β) : Data u (computed base G ν) := by
  intro j before
  apply closed_mono (β := β)
  · intro x
    rw [candidate]
    cases eq : requirements G ((indices n).map (template ν)) x with
    | nil => exact .inr (closed_lift _)
    | cons y ys =>
      apply Or.inl
      apply forced G ((indices n).map (template ν)) sol.1
      · intro p mem
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
        rw [template_eq mgu sol.2]
        exact sol.1 i
      · change y ∈ _
        rw [eq]
        exact .head _
  · rw [template_eq mgu sol.2]
    exact early j before

end JCA.Colouring.Single

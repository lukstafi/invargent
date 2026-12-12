import JCA.Restricted.Cuts
import JCA.Restricted.Pinned

namespace JCA.Restricted
open Programs Pattern

variable {S X H : Type} {r : S → Nat} (P : Program r X) [DecidableEq S]

def mask (x : X) := overlay (good P false x) (good P true x)

/-- Separate witnesses guide the trim but impose no agreement between
    their values. The same cut works for both. -/
theorem shorten (lin : Independent P) {Q : X → P.Term H} (ok : Accept P Q) :
    ∃ R : X → P.Term (Option H), Accept P R ∧ ∀ x, Cut (R x) (mask P x) := by
  obtain ⟨g,⟨θ,e⟩,c,l⟩ := example_of_ok P ok false
  obtain ⟨h,⟨ρ,f⟩,d,u⟩ := example_of_ok P ok true
  have a (x : X) : Sees (good P false x) ((Q x).eval θ) := by
    rw [← e,l]
    exact seen _ _
  have b (x : X) : Sees (good P true x) ((Q x).eval ρ) := by
    rw [← f,u]
    exact seen _ _
  have pieces (x : X) := trim _ _ _ θ ρ (a x) (b x)
  let R := fun x => (pieces x).choose
  have same (δ : Option H → P.Ty) (i : Bool) (x : X) :
      Same (good P i x) ((Q x).eval (fun y => δ (some y))) ((R x).eval δ) := by
    cases i
    · exact ((pieces x).choose_spec.2 δ).1
    · exact ((pieces x).choose_spec.2 δ).2
  have agree (δ : Option H → P.Ty) :
      Agrees P (fun x => (Q x).eval (fun y => δ (some y))) (fun x => (R x).eval δ) :=
    ⟨fun i x => (Same.prefix (intro P i x) (use P i) (same δ i x)).observed,
      fun i x => (same δ i x).observed⟩
  refine ⟨R,preserve P lin ok ?_ ?_,fun x => (pieces x).choose_spec.1⟩
  · rintro t ⟨δ,m⟩
    rw [funext m]
    exact ⟨_,⟨_,fun _ => rfl⟩,agree (fun y => y.elim P.R δ)⟩
  · rintro t ⟨δ,m⟩
    rw [funext m]
    exact ⟨_,⟨_,fun _ => rfl⟩,agree δ⟩

theorem enough (lin : Independent P) : Enough P (mask P) := by
  intro H Q ok
  obtain ⟨R,a,cut⟩ := shorten P lin ok
  exact ⟨_,R,a,Cut.enumeration P.R _ _ (fun j => cut (P.xs.items.get j))⟩

variable [DecidableEq X] [∀ i, DecidableEq (P.β i)] [∀ i, DecidableEq (P.γ i)]

theorem independent_solve (syms : Roster S) (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant)
    (h : independent P = true) :
    (search P (mask P)).isSome = true ↔ Core.Inhabits P syms Γ inv :=
  solve_iff P syms Γ inv (enough P ((independent_iff P).mp h))

end JCA.Restricted

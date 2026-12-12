import JCA.Colouring.SingleDecode

namespace JCA.Colouring.Single
open Decision
variable {S : Type} {rank : S → Nat} {n : Nat} [DecidableEq S]

/-- Solve the input equations, then solve the output templates. Match
    their forced cuts against the single visible generator, reconstruct
    a scoped strategy and check its conclusion by syntactic identities. -/
def solve (base : Tree rank) (U : Fin n → Prop) [DecidablePred U] (u : Fin n)
    (D C : Constraint rank (Fin n)) : Option (Bodies rank n) :=
  (unify D).bind fun μ =>
  (unify (equations U μ C)).bind fun ν =>
  let B := strategy base U u μ (computed base (μ u) ν)
  if identities C (fun i => (B i).sub μ) then some B else none

variable {U : Fin n → Prop} [DecidablePred U] {u : Fin n}
    {D C : Constraint rank (Fin n)} {B : Bodies rank n}

theorem sound (A : Alphabet rank) (visible : Visible U u) (only : InputOnly U D)
    (h : solve A.base U u D C = some B) :
    Strategy U B ∧ (∃ θ, Holds D (read B θ)) ∧
      (∀ θ, Holds D (read B θ) → Holds C (read B θ)) := by
  simp only [solve,Option.bind_eq_some] at h
  obtain ⟨μ,hμ,ν,_,last⟩ := h
  split at last
  · rename_i yes
    cases last
    have mgu := unify_mgu hμ
    have ok := scope (μ := μ) (β := computed A.base (μ u) ν) A.base U visible
    refine ⟨ok,⟨_,(premise only ok _).mpr (mgu.unifies.instances fun _ => A.base)⟩,?_⟩
    intro θ sat
    apply (holds_map C _ θ).mp
    apply (mgu.entails A).mpr _ θ ((premise only ok _).mp sat)
    exact (unifies_map ..).mpr ((identities_iff ..).mp yes)
  · contradiction

theorem complete (A : Alphabet rank) (visible : Visible U u) (only : InputOnly U D)
    (answer : One U D C) : ∃ B, solve A.base U u D C = some B := by
  obtain ⟨_,_,⟨θ,sat⟩,_⟩ := (one_iff A _ _ _).mp answer
  obtain ⟨μ,hμ⟩ := Option.isSome_iff_exists.mp ((unify_iff A.base D).mpr ⟨_,sat⟩)
  obtain ⟨β,sol,data⟩ := to_solution A visible only (unify_mgu hμ) answer
  obtain ⟨ν,hν⟩ := Option.isSome_iff_exists.mp ((unify_iff A.base (equations U μ C)).mpr
    ⟨_,sol.2.instances fun _ => A.base⟩)
  have mgu := unify_mgu hν
  have recovered := (computed_iff A.base (μ u) mgu).mpr ⟨β,sol⟩
  have eq := correct A.base U visible recovered (computed_data A.base mgu sol data)
  refine ⟨strategy A.base U u μ (computed A.base (μ u) ν),?_⟩
  simp only [solve,Option.bind_eq_some]
  exact ⟨μ,hμ,ν,hν,if_pos ((identities_iff ..).mpr eq)⟩

/-- In particular this decides ∃* ∀ ∃* ∀* with one input-only
    implication, including on branching signatures. -/
theorem solve_iff (A : Alphabet rank) (visible : Visible U u) (only : InputOnly U D) :
    (solve A.base U u D C).isSome = true ↔ One U D C := by
  rw [Option.isSome_iff_exists]
  exact ⟨fun ⟨B,h⟩ => (one_iff A _ _ _).mpr ⟨B,sound A visible only h⟩,
    complete A visible only⟩

end JCA.Colouring.Single

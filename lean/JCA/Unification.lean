import JCA.Pivot

namespace JCA
open Pattern
variable {S X Y : Type} {rank : S → Nat}
    {D C : Constraint rank X} {ps : List (Pivot rank X)}

/-- A run keeps the address and the two sides of each binding. The
    current equation system is the result of all preceding bindings. -/
inductive Run : Constraint rank X → List (Pivot rank X) → Prop where
  | done {D} (identity : ∀ e ∈ D, e.lhs = e.rhs) : Run D []
  | step {D a ps} (found : Pivot.InSystem a D)
      (rest : Run (D.map (Eqn.map a.bind)) ps) : Run D (a :: ps)

theorem guided (D : Constraint rank X) {η : X → Tree rank} (h : Holds D η)
    (xs : List X) (cover : Covers D xs) : ∃ ps, Run D ps ∧ ps.length ≤ xs.length := by
  classical
  by_cases mismatch : ∃ e ∈ D, e.lhs ≠ e.rhs
  · obtain ⟨e,mem,ne⟩ := mismatch
    obtain ⟨path,x,u,w⟩ := Walk.find ne (h e mem)
    let a : Pivot rank X := ⟨path,x,u⟩
    have found : a.InSystem D := ⟨e,mem,w⟩
    obtain ⟨ys,lt,small,_⟩ := Pivot.reduces found cover h
    obtain ⟨ps,run,bound⟩ := guided _ (Pivot.next found h) ys small
    exact ⟨a :: ps, .step found run, by simp only [List.length_cons]; omega⟩
  · exact ⟨[], .done fun e he => Classical.byContradiction fun ne => mismatch ⟨e,he,ne⟩,
      Nat.zero_le _⟩
termination_by xs.length

noncomputable def compose : List (Pivot rank X) → X → Pattern rank X
  | [] => hole
  | a :: ps => fun x => (a.bind x).sub (compose ps)

namespace Run

theorem unifies (run : Run D ps) : Unifies D (compose ps) := by
  induction run with
  | done h =>
    intro e mem
    rw [h e mem]
  | step _ _ ih => exact (unifies_map ..).mp ih

theorem factors (run : Run D ps) {σ : X → Pattern rank Y} (h : Unifies D σ) :
    ∀ x, (compose ps x).sub σ = σ x := by
  induction run with
  | done => exact fun _ => rfl
  | @step D a ps found _ ih =>
    have eq := Pivot.compatible found h
    have next : Unifies (D.map (Eqn.map a.bind)) σ := by
      rw [unifies_map,eq]
      exact h
    intro x
    rw [compose,sub_sub,funext (ih next)]
    exact congrFun eq x

theorem ground (run : Run D ps) {θ : X → Tree rank} (h : Holds D θ) :
    ∀ x, (compose ps x).eval θ = θ x := by
  induction run with
  | done => exact fun _ => rfl
  | @step D a ps found _ ih =>
    intro x
    rw [compose,eval_sub,funext (ih (Pivot.next found h))]
    exact congrFun (Pivot.preserves found h) x

end Run

/-- A unifier which fixes every other unifier on the right, even after
    changing the set of residual variables. -/
structure MGU (D : Constraint rank X) (μ : X → Pattern rank X) : Prop where
  unifies : Unifies D μ
  factors : ∀ {Y : Type} {σ : X → Pattern rank Y}, Unifies D σ → ∀ x, (μ x).sub σ = σ x

theorem Run.mgu (run : Run D ps) : MGU D (compose ps) := ⟨run.unifies,run.factors⟩

theorem mgu_of_holds {θ : X → Tree rank} (h : Holds D θ) : ∃ μ, MGU D μ := by
  obtain ⟨_,run,_⟩ := guided D h _ (covered D)
  exact ⟨_,run.mgu⟩

theorem satisfiable_iff (base : Tree rank) : (∃ θ, Holds D θ) ↔ ∃ μ, MGU D μ := by
  constructor
  · rintro ⟨_,h⟩; exact mgu_of_holds h
  · rintro ⟨_,h⟩; exact ⟨_,h.unifies.instances fun _ => base⟩

namespace MGU
variable {μ : X → Pattern rank X} (h : MGU D μ)
include h

theorem idempotent (x : X) : (μ x).sub μ = μ x := h.factors h.unifies x

theorem ground {θ : X → Tree rank} (ok : Holds D θ) : (fun x => (μ x).eval θ) = θ := by
  obtain ⟨ps,run,_⟩ := guided D ok _ (covered D)
  funext x
  have eq := congrArg (eval θ) (h.factors run.unifies x)
  simpa only [eval_sub,funext (run.ground ok),run.ground ok] using eq

theorem instances (θ : X → Tree rank) :
    Holds D θ ↔ ∃ ρ, ∀ x, θ x = (μ x).eval ρ := by
  constructor
  · intro ok
    exact ⟨θ,fun x => congrFun (h.ground ok).symm x⟩
  · rintro ⟨ρ,eq⟩; rw [funext eq]
    exact h.unifies.instances ρ

/-- The relevance check can use syntactic identities after unification. -/
theorem entails (A : Alphabet rank) : (∀ θ, Holds D θ → Holds C θ) ↔ Unifies C μ := by
  constructor
  · intro imp e he
    apply separate A
    intro θ
    rw [eval_sub,eval_sub]
    exact imp _ (h.unifies.instances θ) e he
  · intro hc θ hd
    exact (h.ground hd) ▸ hc.instances θ

end MGU

theorem check_iff (A : Alphabet rank) :
    ((∃ θ, Holds D θ) ∧ ∀ θ, Holds D θ → Holds C θ) ↔
      ∃ μ, MGU D μ ∧ Unifies C μ := by
  constructor
  · rintro ⟨⟨_,sat⟩,imp⟩
    obtain ⟨_,mgu⟩ := mgu_of_holds sat
    exact ⟨_,mgu,(mgu.entails A).mp imp⟩
  · rintro ⟨_,mgu,ok⟩
    exact ⟨(satisfiable_iff A.base).mpr ⟨_,mgu⟩,(mgu.entails A).mpr ok⟩

end JCA

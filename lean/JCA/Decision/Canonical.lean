import JCA.Decision.Frame

namespace JCA.Decision.Active
open Pattern Certificate

variable {S : Type} {rank : S → Nat} {n : Nat}
  {U : Fin n → Prop} {D C : Constraint rank (Fin n)}
  {μ ν Y B : Bodies rank n}

theorem Frame.data (f : Frame U D C μ Y B) {i} (initial : Datum U i) :
    Ground (Y i) := by
  have g := plain f.scope initial
  rw [← f.produces i,g.sub Y]
  exact g

theorem Frame.pinned (mgu : MGU D μ) (f : Frame U D C μ Y B)
    {x} (fix : Pinned U μ x) : Ground (Y x) := by
  obtain ⟨i,initial,occ⟩ := fix
  have pre : Unifies D Y := fun e m => f.solves e (List.mem_append_left _ m)
  intro y h
  have clash := f.data initial y
  rw [← mgu.factors pre i] at clash
  exact clash ((occurs_sub ..).mpr ⟨x,occ,h⟩)

/-- Any letter occurring in the value of an input is a bare rigid
    leaf in that input's premise template. -/
theorem Frame.visible (base : Tree rank) (inside : InputOnly (Source U) D)
    (mgu : MGU D μ) (f : Frame U D C μ Y B) {i x}
    (ui : U i) (h : occurs x (Y i)) : Rigid U μ x ∧ occurs x (μ i) := by
  have pre : Unifies D Y := fun e m => f.solves e (List.mem_append_left _ m)
  rw [← mgu.factors pre i,occurs_sub] at h
  obtain ⟨z,here,occ⟩ := h
  rcases residual base inside mgu (.inl ui) here with fixed | free
  · exact (f.pinned mgu fixed x occ).elim
  · rw [f.fixes _ free] at occ
    cases (show x = z from occ)
    exact ⟨free,here⟩

section Tests

variable (U : Fin n → Prop) [DecidablePred U] (μ ν : Bodies rank n)

instance datumDecision (i : Fin n) : Decidable (Datum U i) := by unfold Datum; infer_instance
instance sourceDecision (i : Fin n) : Decidable (Source U i) := by unfold Source; infer_instance

instance pinnedDecision (x : Fin n) : Decidable (Pinned U μ x) :=
  decidable_of_iff (∃ i ∈ names n, Datum U i ∧ x ∈ (μ i).vars) (by simp [Pinned])

variable [DecidableEq S]
attribute [local instance] termEq

instance rigidDecision (x : Fin n) : Decidable (Rigid U μ x) := by unfold Rigid; infer_instance

/-- If ν maps a rigid input x to a bare variable q, the only possible
    assignment at q is x. A later test rejects conflicting requests. -/
def request (q : Fin n) :=
  (names n).find? fun x => decide (Rigid U μ x ∧ ν x = hole q)

def seed (base : Tree rank) (q : Fin n) : Term rank n :=
  match request U μ ν q with
  | none => lift base
  | some x => hole x

def canonical (base : Tree rank) : Bodies rank n :=
  fun i => (ν i).sub (seed U μ ν base)

/-- Within one template all residuals must either be fixed by a rigid
    letter or all be unconstrained by rigid letters. -/
def Uniform (i : Fin n) :=
  ∀ x, occurs x (ν i) → ∀ y, occurs y (ν i) →
    (request U μ ν x).isSome = (request U μ ν y).isSome

end Tests

variable [DecidablePred U] [DecidableEq S]
  (mgu : MGU (D ++ C) ν) (f : Frame U D C μ Y B) (base : Tree rank)

attribute [local instance] termEq

theorem request_some {q x} (h : request U μ ν q = some x) :
    Rigid U μ x ∧ ν x = hole q := by
  have a := List.find?_some h
  exact of_decide_eq_true a

theorem request_hit {q x} (h : Rigid U μ x) (bare : ν x = hole q) :
    ∃ j, request U μ ν q = some j :=
  Option.isSome_iff_exists.mp (by
    cases e : request U μ ν q with
    | some => rfl
    | none => exact (List.find?_eq_none.mp e x (mem_names x) (decide_eq_true ⟨h,bare⟩)).elim)

theorem seed_support {x q} (h : occurs x (seed U μ ν base q)) :
    Rigid U μ x ∧ request U μ ν q = some x := by
  unfold seed at h
  split at h
  · exact (no_lift base x h).elim
  · rename_i y eq
    cases (show x = y from h)
    exact ⟨(request_some eq).1,eq⟩

theorem canonical_support {x i} (h : occurs x (canonical U μ ν base i)) :
    Rigid U μ x := by
  obtain ⟨q,_,occ⟩ := (occurs_sub ..).mp h
  exact (seed_support base occ).1

include mgu f in
theorem requested {q x} (h : request U μ ν q = some x) : Y q = hole x := by
  obtain ⟨rigid,bare⟩ := request_some h
  have eq := mgu.factors f.solves x
  rw [bare,sub,f.fixes x rigid] at eq
  exact eq

include mgu f in
theorem canonical_fixes {x} (r : Rigid U μ x) : canonical U μ ν base x = hole x := by
  have eq := (mgu.factors f.solves x).trans (f.fixes x r)
  unfold canonical
  cases e : ν x with
  | node => rw [e,sub] at eq; contradiction
  | hole q =>
    rw [e,sub] at eq
    obtain ⟨y,found⟩ := request_hit r e
    exact (show seed U μ ν base q = hole y by simp [seed,found]).trans
      ((requested mgu f found).symm.trans eq)

include mgu f in
theorem forced_template {i} (uniform : Uniform U μ ν i) {x}
    (mixed : occurs x (canonical U μ ν base i)) : canonical U μ ν base i = Y i := by
  obtain ⟨q,here,occ⟩ := (occurs_sub ..).mp mixed
  obtain ⟨_,hit⟩ := seed_support base occ
  refine (congr_sub (σ := seed U μ ν base) (τ := Y) (ν i) ?_).trans (mgu.factors f.solves i)
  intro y mem
  have yes := uniform y mem q here
  rw [hit] at yes
  obtain ⟨u,e⟩ := Option.isSome_iff_exists.mp yes
  simp [seed,e,requested mgu f e]

end JCA.Decision.Active

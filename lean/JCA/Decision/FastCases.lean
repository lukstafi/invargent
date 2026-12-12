import JCA.Decision.Generate

namespace JCA.Decision.Active
open Pattern Certificate

variable {S : Type} {rank : S → Nat} {n : Nat}
  {U : Fin n → Prop} {D C : Constraint rank (Fin n)}
  {μ ν Y B : Bodies rank n}

def Final (U : Fin n → Prop) (i : Fin n) := ∀ x, U x → x < i
def ThreeBlock (U : Fin n → Prop) := ∀ i, ¬ U i → Datum U i ∨ Final U i

theorem single_leaf (mono : ∀ g, rank g ≤ 1) {p : Term rank n} {x y}
    (h : occurs x p) (k : occurs y p) : x = y := by
  induction p with
  | hole i => exact (show x = i from h).trans (Eq.symm k)
  | node g args ih =>
    obtain ⟨i,hi⟩ := h
    obtain ⟨j,hj⟩ := k
    have := mono g
    have same : i = j := by omega
    subst j
    exact ih i hi hj

theorem makes_ground {vars : List (Fin n)} {t : Term rank n} (h : Ground t) :
    Makes Y vars t := ⟨t,fun i occ => (h i occ).elim,h.sub _⟩

variable [DecidablePred U] [DecidableEq S]

/-- Check the shape of each output template and its available inputs.
    The result also applies to individual branching instances with
    interleaved quantifiers. -/
def Simple (U : Fin n → Prop) [DecidablePred U] (μ ν : Bodies rank n) :=
  ∀ i, ¬ U i → Datum U i ∨ Final U i ∨
    Uniform U μ ν i ∧ (∀ j, U j → j < i → Uniform U μ ν j)

theorem simple_blocks (h : ThreeBlock U) : Simple U μ ν :=
  fun i hi => (h i hi).elim Or.inl (fun a => .inr (.inl a))

theorem simple_monadic (mono : ∀ g, rank g ≤ 1) : Simple U μ ν := by
  have all (i) : Uniform U μ ν i := by
    intro x hx y hy
    rw [single_leaf mono hx hy]
  exact fun i _ => .inr (.inr ⟨all i,fun j _ _ => all j⟩)

variable (base : Tree rank) (premise : MGU D μ) (joint : MGU (D ++ C) ν)
  (inside : InputOnly (Source U) D) (f : Frame U D C μ Y B)

include joint f in
theorem canonical_subset {x i} (mixed : occurs x (canonical U μ ν base i)) :
    occurs x (Y i) := by
  obtain ⟨q,here,occ⟩ := (occurs_sub ..).mp mixed
  have fixed := requested joint f (seed_support base occ).2
  rw [← joint.factors f.solves i,occurs_sub]
  exact ⟨q,here,by rw [fixed]; exact rfl⟩

include premise joint inside f in
theorem same_input {i x} (ui : U i) (uniform : Uniform U μ ν i) (mixed : occurs x (Y i)) :
    canonical U μ ν base i = Y i := by
  obtain ⟨rigid,occ⟩ := f.visible base inside premise ui mixed
  have active : Unifies D (canonical U μ ν base) := fun e m =>
    specialize joint.unifies (seed U μ ν base) e (List.mem_append_left _ m)
  apply forced_template joint f base uniform (x := x)
  rw [← premise.factors active i,occurs_sub]
  exact ⟨x,occ,by rw [canonical_fixes joint f base rigid]; exact rfl⟩

include premise joint inside f in
/-- A pure generator in the old expression can be replaced by its
    value directly. Every mixed generator is still available. -/
theorem replay_body {i} (hi : ¬ U i) (same : canonical U μ ν base i = Y i)
    (all : ∀ j, U j → j < i → Uniform U μ ν j) :
    Makes (canonical U μ ν base) (earlier U i) (canonical U μ ν base i) := by
  classical
  let adapt : Bodies rank n := fun j => if Ground (Y j) then Y j else hole j
  have agree (j) (occ : occurs j (B i)) : (adapt j).sub (canonical U μ ν base) = Y j := by
    obtain ⟨input,lt⟩ := f.scope.2 i hi j occ
    unfold adapt
    split
    · rename_i ground
      exact ground.sub _
    · rename_i mixed
      obtain ⟨x,hx⟩ := Classical.not_forall.mp mixed
      exact same_input base premise joint inside f input (all j input lt)
        (Classical.byContradiction hx)
  refine ⟨(B i).sub adapt,?_,?_⟩
  · intro x occ
    obtain ⟨j,hj,hx⟩ := (occurs_sub ..).mp occ
    unfold adapt at hx
    split at hx
    · rename_i ground
      exact (ground x hx).elim
    · cases (show x = j from hx)
      exact (mem_earlier ..).mpr (f.scope.2 i hi _ hj)
  · rw [sub_sub,congr_sub (τ := Y) (B i) agree,f.produces,same]

include premise joint inside f in
/-- In the three-block and monadic cases setting every unconstrained
    residual to the same ground term preserves solvability. -/
theorem canonical_makes (simple : Simple U μ ν) (i) (hi : ¬ U i) :
    Makes (canonical U μ ν base) (earlier U i) (canonical U μ ν base i) := by
  by_cases ground : Ground (canonical U μ ν base i)
  · exact makes_ground ground
  obtain ⟨x,hx⟩ := Classical.not_forall.mp ground
  have mixed := Classical.byContradiction hx
  rcases simple i hi with data | last | ⟨out,inputs⟩
  · exact (f.data data x (canonical_subset base joint f mixed)).elim
  · refine ⟨canonical U μ ν base i,?_,?_⟩
    · intro y occ
      have h := (canonical_support base occ).1
      exact (mem_earlier ..).mpr ⟨h,last _ h⟩
    · exact (congr_sub (τ := hole) _ (fun _ occ =>
        canonical_fixes joint f base (canonical_support base occ))).trans (sub_id _)
  · exact replay_body base premise joint inside f hi
      (forced_template joint f base out mixed) inputs

end JCA.Decision.Active

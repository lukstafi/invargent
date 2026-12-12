import JCA.Decision.Two

namespace JCA.Decision.Active
open Pattern Certificate

variable {S : Type} {rank : S → Nat} {n : Nat}
  {U : Fin n → Prop} {D C : Constraint rank (Fin n)}
  {μ ν Y Z B : Bodies rank n}

/-- A residual value is protected exactly when some input contains it. -/
def Protected (U : Fin n → Prop) (Y : Bodies rank n) (p : Term rank n) :=
  ∃ i, U i ∧ p ∈ full (Y i)

theorem occurs_below {p : Term rank n} {x} (h : occurs x p) (Y : Bodies rank n) :
    Y x ∈ full (p.sub Y) := by
  induction p with
  | hole y => cases (show x = y from h); exact full_root _
  | node g args ih =>
    obtain ⟨j,o⟩ := h
    rw [sub,full]
    exact .tail _ (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,ih j o⟩)

theorem keep {δ : Bodies rank n} (preserve : ∀ x, Protected U Y (Y x) → δ x = Y x)
    {p : Term rank n} (keep : Protected U Y (p.sub Y)) : p.sub δ = p.sub Y := by
  obtain ⟨i,ui,mem⟩ := keep
  exact congr_sub _ fun x occ => preserve _ ⟨i,ui,
    contains_full (closed_full _) mem _ (occurs_below occ _)⟩

theorem makes_node {vars : List (Fin n)} {g : S} (children : Fin (rank g) → Term rank n)
    (each : ∀ i, Makes Z vars (children i)) : Makes Z vars (node g children) := by
  let args := fun i => (each i).choose
  have ok (i) : Uses vars (args i) ∧ (args i).sub Z = children i := (each i).choose_spec
  refine ⟨node g args,fun x ⟨i,h⟩ => (ok i).1 x h,?_⟩
  rw [sub]
  congr 1
  exact funext (fun i => (ok i).2)

/-- Changing unprotected values to ground terms leaves every permitted
    construction possible, even if the same residual occurs elsewhere. -/
theorem transfer {δ : Bodies rank n}
    (preserve : ∀ x, Protected U Y (Y x) → δ x = Y x)
    (change : ∀ x, δ x = Y x ∨ Ground (δ x))
    (inputs : ∀ i, U i → Z i = Y i) {vars : List (Fin n)} (valid : ∀ i ∈ vars, U i)
    {p : Term rank n} (old : Makes Y vars (p.sub Y)) : Makes Z vars (p.sub δ) := by
  induction p with
  | hole x =>
    rw [sub]
    rcases change x with eq | pure
    · rw [eq]
      obtain ⟨b,allowed,h⟩ := old
      exact ⟨b,allowed,(congr_sub _ (fun i o => inputs i (valid i (allowed i o)))).trans h⟩
    · exact makes_ground pure
  | node g args ih =>
    obtain ⟨b,allowed,h⟩ := old
    cases b with
    | hole x =>
      have ux := valid x (allowed x rfl)
      rw [keep preserve (p := node g args) ⟨x,ux,by rw [← h,sub]; exact full_root _⟩]
      exact ⟨hole x,allowed,(inputs x ux).trans h⟩
    | node f ys =>
      rw [sub,sub] at h
      have eq := (node.inj h).1
      subst f
      refine makes_node _ (fun i => ih i ⟨ys i,fun x o => allowed x ⟨i,o⟩,?_⟩)
      exact congrFun (eq_of_heq (node.inj h).2) i

def ProtectedSlots (U : Fin n → Prop) (ν Y : Bodies rank n) :=
  ∀ i x, occurs x (ν i) → ¬ Ground (Y x) → Protected U Y (Y x)

variable [DecidablePred U] [DecidableEq S]

/-- Generalized finite-subterm step of Round 20. Keep all inputs, and
    replace every residual outside all inputs by the same ground tree. -/
theorem prune (base : Tree rank) (joint : MGU (D ++ C) ν) (f : Frame U D C μ Y B) :
    ∃ Z T, Frame U D C μ Z T ∧ ProtectedSlots U ν Z := by
  classical
  let δ : Bodies rank n := fun x => if Protected U Y (Y x) then Y x else lift base
  let W : Bodies rank n := fun i => (ν i).sub δ
  have preserve (x) (h : Protected U Y (Y x)) : δ x = Y x := if_pos h
  have change (x) : δ x = Y x ∨ Ground (δ x) := by
    unfold δ
    split
    · exact .inl rfl
    · exact .inr (no_lift base)
  have inputs (i) (ui : U i) : W i = Y i := by
    refine (keep preserve (p := ν i) ⟨i,ui,?_⟩).trans (joint.factors f.solves i)
    rw [joint.factors f.solves i]
    exact full_root _
  have fixes (x) (r : Rigid U μ x) := (inputs x r.1).trans (f.fixes _ r)
  have make (i) (hi : ¬ U i) : Makes W (earlier U i) (W i) := by
    apply transfer preserve change inputs (fun j m => ((mem_earlier ..).mp m).1) (p := ν i)
    rw [joint.factors f.solves]
    exact ⟨B i,fun j o => (mem_earlier ..).mpr (f.scope.2 i hi j o),f.produces i⟩
  obtain ⟨T,ok⟩ := extract_complete fixes make
  refine ⟨W,T,extract_ok ok (specialize joint.unifies δ),?_⟩
  intro i x occ mixed
  have eq : W x = δ x := by simp [W,recover_id occ (joint.idempotent i),sub]
  rw [eq] at mixed ⊢
  unfold δ at mixed ⊢
  split
  · rename_i h
    obtain ⟨j,input,mem⟩ := h
    exact ⟨j,input,by rw [inputs _ input]; exact mem⟩
  · rename_i h
    rw [if_neg h] at mixed
    exact (mixed (no_lift base)).elim

end JCA.Decision.Active

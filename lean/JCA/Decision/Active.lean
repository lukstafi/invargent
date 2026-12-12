import JCA.Decision.Emit

namespace JCA.Decision.Active
open Pattern Certificate

variable {S : Type} {rank : S → Nat} {n : Nat}
  (U : Fin n → Prop)

/-- Initial data lie before the first universal move. A premise in
    this fragment may mention the data as well as the inputs. -/
def Datum (i : Fin n) := ¬ U i ∧ ∀ j, U j → ¬ j < i
def Source (i : Fin n) := U i ∨ Datum U i

def Pinned (μ : Bodies rank n) (x : Fin n) :=
  ∃ i, Datum U i ∧ occurs x (μ i)

/-- An input surviving premise unification is still free at fixed data
    precisely when no data coordinate contains it. -/
def Rigid (μ : Bodies rank n) (x : Fin n) :=
  U x ∧ μ x = hole x ∧ ¬ Pinned U μ x

def Ground (t : Term rank n) := ∀ x, ¬ occurs x t

variable {U} {D C : Constraint rank (Fin n)} {B μ : Bodies rank n}

theorem plain {i : Fin n} (s : Strategy U B) (initial : Datum U i) :
    Ground (B i) := by
  intro x occ
  have early := s.2 i initial.1 x occ
  exact initial.2 x early.1 early.2

theorem Ground.sub {p : Term rank n} (h : Ground p) (σ : Bodies rank n) : p.sub σ = p :=
  (congr_sub (τ := hole) p (fun x occ => (h x occ).elim)).trans (sub_id p)

theorem Ground.eval {p : Term rank n} (h : Ground p) (g t : Inputs rank n) :
    p.eval g = p.eval t := congr_eval _ (fun x occ => (h x occ).elim)

theorem Ground.lift {p : Term rank n} (h : Ground p) (g : Inputs rank n) :
    Pattern.lift (p.eval g) = p := by
  induction p with
  | hole x => exact (h x rfl).elim
  | node s args ih =>
    rw [Pattern.eval,Pattern.lift]
    congr 1
    funext j
    exact ih j (fun x o => h x ⟨j,o⟩)

theorem recover_id {p : Term rank n} {σ : Bodies rank n} {x : Fin n}
    (occ : occurs x p) (h : p.sub σ = p) : σ x = hole x := by
  induction p with
  | hole y => cases (show x = y from occ); exact h
  | node s args ih =>
    obtain ⟨i,hx⟩ := occ
    exact ih i hx (congrFun (eq_of_heq (node.inj h).2) i)

theorem same_on_source {I : Fin n → Prop} (inside : InputOnly I D)
    (ok : Unifies D μ) {τ : Bodies rank n} (h : ∀ i, I i → μ i = τ i) : Unifies D τ := by
  intro e mem
  rw [← congr_sub (σ := μ) e.lhs (fun i m => h i (inside e mem i (.inl m))),
    ← congr_sub (σ := μ) e.rhs (fun i m => h i (inside e mem i (.inr m)))]
  exact ok _ mem

/-- A most general unifier cannot insert an output absent from D into
    the premise's data and inputs. Changing that output would still solve D. -/
theorem support (base : Tree rank) {I : Fin n → Prop} (inside : InputOnly I D)
    (mgu : MGU D μ) {i x : Fin n} (src : I i) (h : occurs x (μ i)) : I x := by
  apply Classical.byContradiction
  intro nx
  let σ : Bodies rank n := fun j => if j = x then lift base else μ j
  have leave (j) (hj : I j) : μ j = σ j := by
    exact (if_neg (show j ≠ x from fun eq => nx (eq ▸ hj))).symm
  have fixed := (mgu.factors (same_on_source inside mgu.unifies leave) i).trans (leave i src).symm
  have clash := recover_id h fixed
  simp only [σ,if_pos rfl] at clash
  exact no_lift base x (by rw [clash]; exact rfl)

theorem residual (base : Tree rank) (inside : InputOnly (Source U) D)
    (mgu : MGU D μ) {i x : Fin n} (src : Source U i) (h : occurs x (μ i)) :
    Pinned U μ x ∨ Rigid U μ x := by
  have free := recover_id h (mgu.idempotent i)
  rcases support base inside mgu src h with input | data
  · by_cases pinned : Pinned U μ x
    · exact .inl pinned
    · exact .inr ⟨input,free,pinned⟩
  · exact .inl ⟨x,data,by rw [free]; exact rfl⟩

/-- Two premise solutions with the same initial data agree on all
    pinned residuals. -/
theorem pinned_equal {g t : Inputs rank n} (mgu : MGU D μ)
    (old : Holds D g) (new : Holds D t) (data : ∀ i, Datum U i → g i = t i)
    {x : Fin n} (pin : Pinned U μ x) : g x = t x := by
  obtain ⟨i,src,occ⟩ := pin
  exact recover occ ((congrFun (mgu.ground old) i).trans
    ((data i src).trans (congrFun (mgu.ground new) i).symm))

theorem determined (base : Tree rank) (inside : InputOnly (Source U) D)
    (mgu : MGU D μ) {g t : Inputs rank n} (old : Holds D g) (new : Holds D t)
    (data : ∀ i, Datum U i → g i = t i) (free : ∀ x, Rigid U μ x → g x = t x)
    {i : Fin n} (src : Source U i) : g i = t i := by
  have same : (μ i).eval g = (μ i).eval t := congr_eval _ (fun _ occ =>
    (residual base inside mgu src occ).elim (pinned_equal mgu old new data) (free _))
  exact (congrFun (mgu.ground old) i).symm.trans (same.trans (congrFun (mgu.ground new) i))

end JCA.Decision.Active

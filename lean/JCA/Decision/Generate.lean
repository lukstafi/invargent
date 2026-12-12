import JCA.Decision.Canonical

namespace JCA.Decision.Active
open Pattern Certificate
variable {X S : Type} {rank : S → Nat} {n : Nat}

/-- Sequence a finite family of optional results. -/
def assemble : (k : Nat) → (Fin k → Option X) → Option (Fin k → X)
  | 0, _ => some Fin.elim0
  | k+1, f =>
    (f 0).bind fun x =>
      (assemble k (fun i => f i.succ)).bind fun rest => some (Fin.cases x rest)

theorem assembled (f : Fin n → Option X) (g : Fin n → X) :
    assemble n f = some g ↔ ∀ i, f i = some (g i) := by
  induction n with
  | zero =>
    exact ⟨fun _ i => Fin.elim0 i,fun _ => congrArg some (funext fun i => Fin.elim0 i)⟩
  | succ n ih =>
    rw [assemble]
    simp only [Option.bind_eq_some,Option.some.injEq]
    constructor
    · rintro ⟨x,mx,xs,m,rfl⟩ i
      cases i using Fin.cases with
      | zero => exact mx
      | succ j => exact (ih _ _).mp m j
    · intro h
      refine ⟨g 0,h 0,fun j => g j.succ,(ih _ _).mpr (fun j => h j.succ),?_⟩
      funext i
      cases i using Fin.cases <;> rfl

theorem assemble_ok (f : Fin n → Option X) (ok : ∀ i, ∃ x, f i = some x) :
    ∃ g, assemble n f = some g := by
  let g := fun i => (ok i).choose
  exact ⟨g,(assembled _ _).mpr fun i => (ok i).choose_spec⟩

def Uses (vars : List (Fin n)) (p : Term rank n) := ∀ i, occurs i p → i ∈ vars

def Makes (Y : Bodies rank n) (vars : List (Fin n)) (t : Term rank n) :=
  ∃ p, Uses vars p ∧ p.sub Y = t

variable [DecidableEq S]
attribute [local instance] termEq

def matching (Y : Bodies rank n) (vars : List (Fin n)) (t : Term rank n) :=
  vars.find? fun i => decide (Y i = t)

/-- Use a whole earlier input if possible. Otherwise every child has
    to be built separately. A bare unexposed letter cannot be built. -/
def build (Y : Bodies rank n) (vars : List (Fin n)) : Term rank n → Option (Term rank n)
  | .hole x => (matching Y vars (.hole x)).map hole
  | .node g args =>
    match matching Y vars (.node g args) with
    | some i => some (.hole i)
    | none => (assemble (rank g) (fun i => build Y vars (args i))).map (node g)

variable {Y : Bodies rank n} {vars : List (Fin n)} {p t : Term rank n}

theorem match_sound {i} (h : matching Y vars t = some i) :
    Uses (rank := rank) vars (.hole i) ∧ Y i = t := by
  have eq := List.find?_some h
  exact ⟨fun x m => (show x = i from m).symm ▸ List.mem_of_find?_eq_some h,
    of_decide_eq_true eq⟩

theorem built (ok : build Y vars t = some p) : Uses vars p ∧ p.sub Y = t := by
  induction t generalizing p with
  | hole x =>
    rw [build] at ok
    obtain ⟨i,h,rfl⟩ := Option.map_eq_some'.mp ok
    exact match_sound h
  | node g args ih =>
    rw [build] at ok
    split at ok
    · rename_i i h
      cases ok
      exact match_sound h
    obtain ⟨children,h,rfl⟩ := Option.map_eq_some'.mp ok
    have each := fun i => ih i ((assembled _ _).mp h i)
    refine ⟨fun x ⟨i,occ⟩ => (each i).1 x occ,?_⟩
    rw [sub]
    congr 1
    funext i; exact (each i).2

theorem build_match {i} (hit : matching Y vars t = some i) :
    build Y vars t = some (hole i) := by cases t <;> simp [build,hit]

theorem build_complete (ok : Makes Y vars t) : ∃ p, build Y vars t = some p := by
  obtain ⟨p,allowed,rfl⟩ := ok
  induction p with
  | hole x =>
    rw [sub]
    cases e : matching Y vars (Y x) with
    | some => exact ⟨_,build_match e⟩
    | none => exact (List.find?_eq_none.mp e x (allowed x rfl) (decide_eq_true rfl)).elim
  | node g args ih =>
    rw [sub,build]
    split
    · exact ⟨_,rfl⟩
    · obtain ⟨children,h⟩ := assemble_ok (fun i => build Y vars ((args i).sub Y))
        (fun i => ih i (fun x o => allowed x ⟨i,o⟩))
      exact ⟨node g children,by rw [h]; rfl⟩

theorem build_iff : (build Y vars t).isSome = true ↔ Makes Y vars t := by
  rw [Option.isSome_iff_exists]
  exact ⟨fun ⟨p,ok⟩ => ⟨p,built ok⟩,build_complete⟩

variable (U : Fin n → Prop) [DecidablePred U]

def realize (Y : Bodies rank n) :=
  assemble n fun i => if U i then some (hole i) else build Y (earlier U i) (Y i)

theorem realized {B : Bodies rank n} (ok : realize U Y = some B) :
    Strategy U B ∧ ∀ i, (B i).sub Y = Y i := by
  have each := (assembled _ _).mp ok
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i ui
    have h := each i
    rw [if_pos ui,Option.some.injEq] at h
    exact h.symm
  · intro j hj i occ
    have h := each j
    rw [if_neg hj] at h
    exact (mem_earlier ..).mp ((built h).1 i occ)
  · intro i
    have h := each i
    split at h
    · rw [← Option.some.inj h,sub]
    · exact (built h).2

theorem realize_complete (ok : ∀ i, ¬ U i → Makes Y (earlier U i) (Y i)) :
    ∃ B, realize U Y = some B := by
  apply assemble_ok
  intro i
  split
  · exact ⟨_,rfl⟩
  · exact build_complete (ok i (by assumption))

end JCA.Decision.Active

import JCA.Decision.Prune

namespace JCA.Decision.Active
open Pattern Certificate

variable {S : Type} {rank : S → Nat} {n : Nat}
  {U : Fin n → Prop} {D C : Constraint rank (Fin n)}
  {μ ν Y B : Bodies rank n}

/-- In a generator, a residual either contributes a ground tree or
    denotes one rigid input. -/
def Atomic (Y : Bodies rank n) (p : Term rank n) :=
  ∀ x, occurs x p → Ground (Y x) ∨ ∃ y, Y x = hole y

theorem ground_child {p : Term rank n} (h : Ground (p.sub Y)) {x} (occ : occurs x p) :
    Ground (Y x) := fun i m => h i ((occurs_sub ..).mpr ⟨x,occ,m⟩)

theorem source_atomic (base : Tree rank) (inside : InputOnly (Source U) D) (premise : MGU D μ)
    (joint : MGU (D ++ C) ν) (f : Frame U D C μ Y B)
    {i} (src : Source U i) : Atomic Y (ν i) := by
  intro x h
  have pre : Unifies D ν := fun e m => joint.unifies e (List.mem_append_left _ m)
  rw [← premise.factors pre i,occurs_sub] at h
  obtain ⟨z,here,occ⟩ := h
  rcases residual base inside premise src here with pin | free
  · have pure := f.pinned premise pin
    rw [← joint.factors f.solves z] at pure
    exact .inl (ground_child pure occ)
  · have bare := (joint.factors f.solves z).trans (f.fixes z free)
    cases e : ν z with
    | node => rw [e,sub] at bare; contradiction
    | hole y =>
      rw [e] at occ
      cases (show x = y from occ)
      rw [e,sub] at bare
      exact .inr ⟨z,bare⟩

theorem atomic_child {g : S} {args : Fin (rank g) → Term rank n}
    (a : Atomic Y (node g args)) (i) : Atomic Y (args i) := fun x h => a x ⟨i,h⟩

theorem ground_below {s t : Term rank n} (ground : Ground s) (inside : t ∈ full s) :
    Ground t := by
  induction s with
  | hole x => exact (ground x rfl).elim
  | node g args ih =>
    rw [full] at inside
    rcases List.mem_cons.mp inside with rfl | mem
    · assumption
    obtain ⟨_,m,h⟩ := List.mem_flatten.mp mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
    exact ih i (fun x occ => ground x ⟨i,occ⟩) h

/-- A mixed subtree cannot start inside an instantiated ground slot.
    If it starts at a rigid leaf it is exactly that leaf. -/
theorem origin {p t : Term rank n} (a : Atomic Y p) (mixed : ¬ Ground t)
    (inside : t ∈ full (p.sub Y)) : ∃ s ∈ full p, Atomic Y s ∧ s.sub Y = t := by
  induction p with
  | hole x =>
    rw [sub] at inside
    rcases a x rfl with pure | ⟨y,e⟩
    · exact (mixed (ground_below pure inside)).elim
    · rw [e,full,List.mem_singleton] at inside
      exact ⟨_,full_root _,a,e.trans inside.symm⟩
  | node g args ih =>
    rw [sub,full] at inside
    rcases List.mem_cons.mp inside with rfl | mem
    · exact ⟨_,full_root _,a,rfl⟩
    obtain ⟨_,m,h⟩ := List.mem_flatten.mp mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
    obtain ⟨s,subterm,ok,eq⟩ := ih i (atomic_child a i) h
    have sub : s ∈ full (node g args) := contains_full (closed_full _)
      (closed_full _ (full_root (node g args)) i) _ subterm
    exact ⟨s,sub,ok,eq⟩

variable (U : Fin n → Prop) [DecidablePred U]

def pieces (ν : Bodies rank n) :=
  ((names n).filter fun i => decide (U i)).flatMap fun i => full (ν i)

variable {U}

theorem protected_origin (base : Tree rank) (inside : InputOnly (Source U) D) (premise : MGU D μ)
    (joint : MGU (D ++ C) ν) (f : Frame U D C μ Y B)
    {t : Term rank n} (mixed : ¬ Ground t) (keep : Protected U Y t) :
    ∃ s ∈ pieces U ν, Atomic Y s ∧ s.sub Y = t := by
  obtain ⟨i,ui,h⟩ := keep
  rw [← joint.factors f.solves i] at h
  obtain ⟨s,mem,atomic,eq⟩ := origin (source_atomic base inside premise joint f (.inl ui)) mixed h
  exact ⟨s,List.mem_flatMap.mpr ⟨i,List.mem_filter.mpr ⟨mem_names i,decide_eq_true ui⟩,mem⟩,
    atomic,eq⟩

end JCA.Decision.Active

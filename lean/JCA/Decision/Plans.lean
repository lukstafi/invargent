import JCA.Decision.Origin

namespace JCA.Decision.Active
open Pattern Certificate

variable {S : Type} {rank : S → Nat} {n k : Nat}
abbrev Tests (rank : S → Nat) (n : Nat) := List (Constraint rank (Fin n))

/-- If Y solves the original problem, the extra equations retain a
    construction whenever the next solution preserves ground values'
    freedom from rigid letters. Their precise values may change. -/
def Shrinks (Y Z : Bodies rank n) := ∀ x, Ground (Y x) → Ground (Z x)

def Records (Y : Bodies rank n) (choices : Tests rank n) (target : Bodies rank n → Prop) :=
  ∃ E ∈ choices, Unifies E Y ∧ ∀ Z, Shrinks Y Z → Unifies E Z → target Z

variable {Y Z : Bodies rank n} {as bs : Tests rank n} {target : Bodies rank n → Prop}

theorem Records.left (h : Records Y as target) : Records Y (as ++ bs) target := by
  obtain ⟨E,m,ok⟩ := h
  exact ⟨E,List.mem_append_left _ m,ok⟩

theorem Records.right (h : Records Y bs target) : Records Y (as ++ bs) target := by
  obtain ⟨E,m,ok⟩ := h
  exact ⟨E,List.mem_append_right _ m,ok⟩

theorem empty_record (h : ∀ Z, Shrinks Y Z → target Z) : Records Y [[]] target :=
  ⟨[],.head _,by simp [Unifies],fun Z smaller _ => h Z smaller⟩

def combinations (choices : Fin k → Tests rank n) : Tests rank n :=
  (tuples k choices).map fun f => joined f (names k)

theorem choices_record {choices : Fin k → Tests rank n}
    {P : Fin k → Bodies rank n → Prop} (each : ∀ i, Records Y (choices i) (P i)) :
    Records Y (combinations choices) (fun Z => ∀ i, P i Z) := by
  let f := fun i => (each i).choose
  have mem (i) : f i ∈ choices i := (each i).choose_spec.1
  refine ⟨joined f (names k),List.mem_map.mpr ⟨f,(mem_tuples ..).mpr mem,rfl⟩,?_,?_⟩
  · intro e m
    obtain ⟨i,_,h⟩ := List.mem_flatMap.mp m
    exact (each i).choose_spec.2.1 e h
  · intro Z smaller ok i
    exact (each i).choose_spec.2.2 Z smaller
      (fun e m => ok e (List.mem_flatMap.mpr ⟨i,mem_names i,m⟩))

def copies (vars : List (Fin n)) (t : Term rank n) : Tests rank n :=
  vars.map fun j => [⟨t,hole j⟩]

def Construct (vars : List (Fin n)) (t : Term rank n) (Z : Bodies rank n) :=
  Makes Z vars (t.sub Z)

variable {vars : List (Fin n)} {t : Term rank n}

theorem copy_record {i} (allowed : i ∈ vars) (eq : Y i = t.sub Y) :
    Records Y (copies vars t) (Construct vars t) := by
  refine ⟨[⟨t,hole i⟩],List.mem_map.mpr ⟨_,allowed,rfl⟩,?_,?_⟩
  · intro e m
    cases List.mem_singleton.mp m
    exact eq.symm
  · intro Z _ h
    exact ⟨hole i,fun j occ => (show j = i from occ).symm ▸ allowed,(h _ (.head _)).symm⟩

theorem node_record {g : S} {args : Fin (rank g) → Term rank n}
    {choices : Fin (rank g) → Tests rank n}
    (each : ∀ i, Records Y (choices i) (Construct vars (args i))) :
    Records Y (combinations choices) (Construct vars (node g args)) := by
  obtain ⟨E,m,ok,h⟩ := choices_record each
  exact ⟨E,m,ok,fun Z smaller sat => makes_node _ (h Z smaller sat)⟩

/-- A constructor can either consume an entire generator or be built
    from separate children. -/
theorem decompose {g : S} {args : Fin (rank g) → Term rank n}
    {choices : Fin (rank g) → Tests rank n}
    (each : ∀ i, Construct vars (args i) Y → Records Y (choices i) (Construct vars (args i)))
    (ok : Construct vars (node g args) Y) :
    Records Y (copies vars (node g args) ++ combinations choices) (Construct vars (node g args)) := by
  obtain ⟨p,uses,eq⟩ := ok
  cases p with
  | hole x => exact (copy_record (uses x rfl) eq).left
  | node f ys =>
    rw [sub,sub] at eq
    have same := (node.inj eq).1
    subst f
    exact (node_record (fun i => each i ⟨ys i,fun x o => uses x ⟨i,o⟩,
      congrFun (eq_of_heq (node.inj eq).2) i⟩)).right

end JCA.Decision.Active

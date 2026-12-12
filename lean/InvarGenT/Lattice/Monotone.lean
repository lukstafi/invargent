import InvarGenT.Lattice.Samples

namespace InvarGenT.Lattice.Search
variable {p : Order}

def meets : List (Tree p) → Tree p
  | [] => .top
  | t :: ts => .meet t (meets ts)

def joins : List (Tree p) → Tree p
  | [] => .bot
  | t :: ts => .join t (joins ts)

theorem meets_iff (v : Point p) (ts : List (Tree p)) : v.val (meets ts) ↔ ∀ t ∈ ts, v.val t := by
  induction ts with
  | nil => exact iff_of_true rfl (by simp)
  | cons t ts ih =>
    rw [List.forall_mem_cons,← ih]
    exact iff_of_eq (Bool.and_eq_true (v.val t) (v.val (meets ts)))

theorem joins_iff (v : Point p) (ts : List (Tree p)) : v.val (joins ts) ↔ ∃ t ∈ ts, v.val t := by
  induction ts with
  | nil => exact iff_of_false (by intro h; contradiction) (by simp)
  | cons t ts ih =>
    simp [← ih]
    exact iff_of_eq (Bool.or_eq_true (v.val t) (v.val (joins ts)))

theorem meets_scope (s : List Name) (ts : List (Tree p)) :
    (meets ts).InScope s ↔ ∀ t ∈ ts, t.InScope s := by
  induction ts with
  | nil => simp [meets,Tree.InScope,Tree.reads,or_imp,forall_and]
  | cons t ts ih =>
    rw [List.forall_mem_cons,← ih]
    simp [meets,Tree.InScope,Tree.reads,or_imp,forall_and]

theorem joins_scope (s : List Name) (ts : List (Tree p)) :
    (joins ts).InScope s ↔ ∀ t ∈ ts, t.InScope s := by
  induction ts with
  | nil => simp [joins,Tree.InScope,Tree.reads,or_imp,forall_and]
  | cons t ts ih =>
    rw [List.forall_mem_cons,← ih]
    simp [joins,Tree.InScope,Tree.reads,or_imp,forall_and]

def generators (p : Order) : List (Fin p.k) := List.ofFn id

def basis (p : Order) (s : List Name) :=
  (generators p).map Tree.gen ++ s.map Tree.name

def clause (s : List Name) (u : Point p) :=
  meets ((basis p s).filter (u.val ·))

theorem clause_iff (s : List Name) (u v : Point p) :
    v.val (clause s u) ↔ Point.Above s u v := by
  have mem (i : Fin p.k) : i ∈ generators p := List.mem_ofFn.mpr ⟨i,rfl⟩
  simp only [clause,meets_iff,List.mem_filter,and_imp]
  rw [basis,List.forall_mem_append,List.forall_mem_map,List.forall_mem_map]
  simp only [mem,true_implies]
  exact Iff.rfl

theorem clause_scope (s : List Name) (u : Point p) : (clause s u).InScope s := by
  rw [clause,meets_scope]
  intro t m
  rcases List.mem_append.mp (List.mem_filter.mp m).1 with gen | var
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp gen
    simp [Tree.InScope,Tree.reads,or_imp,forall_and]
  · obtain ⟨x,h,rfl⟩ := List.mem_map.mp var
    simp [Tree.InScope,Tree.reads,h]

/-- The least scoped term that is true at all given rows. -/
def dnf (s : List Name) (rows : List (Point p)) :=
  joins (rows.map (clause s))

theorem dnf_iff (s : List Name) (rows : List (Point p)) (v : Point p) :
    v.val (dnf s rows) ↔ ∃ u ∈ rows, Point.Above s u v := by
  rw [dnf,joins_iff]
  constructor
  · rintro ⟨t,m,h⟩
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
    exact ⟨u,mu,(clause_iff ..).mp h⟩
  · rintro ⟨u,m,h⟩
    exact ⟨_,List.mem_map.mpr ⟨u,m,rfl⟩,(clause_iff ..).mpr h⟩

theorem dnf_scope (s : List Name) (rows : List (Point p)) : (dnf s rows).InScope s := by
  rw [dnf,joins_scope,List.forall_mem_map]
  exact fun u _ => clause_scope s u

end InvarGenT.Lattice.Search

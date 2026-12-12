import InvarGenT.Multi.Observation

namespace InvarGenT.Lattice.Multi

open Search
variable {p : Order}

private theorem basis_scoped (s : List Name) {t : Tree p} (m : t ∈ basis p s) :
    t.InScope s := by
  rcases List.mem_append.mp m with gen | var
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp gen
    simp [Tree.InScope,Tree.reads]
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp var
    simp [Tree.InScope,Tree.reads,hx]

/-- One disjunctive clause excluding the given row and every smaller one. -/
def exclude (s : List Name) (u : Point p) :=
  joins ((basis p s).filter (fun t => !u.val t))

theorem exclude_iff (s : List Name) (u v : Point p) :
    ¬ v.val (exclude s u) ↔ Point.Above s v u := by
  have mem (i : Fin p.k) : i ∈ generators p := List.mem_ofFn.mpr ⟨i,rfl⟩
  rw [exclude,joins_iff]
  constructor
  · intro no
    have all (t : Tree p) (h : t ∈ basis p s) (yes : v.val t) : u.val t := by
      cases eq : u.val t with
      | true => rfl
      | false => exact (no ⟨t,List.mem_filter.mpr ⟨h,by simp [eq]⟩,yes⟩).elim
    exact ⟨fun i => all (.gen i) (List.mem_append_left _
      (List.mem_map.mpr ⟨_,mem i,rfl⟩)),fun y m => all (.name y)
      (List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩))⟩
  · rintro h ⟨t,m,yes⟩
    obtain ⟨basisMember,neg⟩ := List.mem_filter.mp m
    exact (Bool.eq_false_iff.mp (by simpa using neg))
      (Point.up h (basis_scoped _ basisMember) yes)

theorem exclude_scope (s : List Name) (u : Point p) : (exclude s u).InScope s := by
  rw [exclude,joins_scope]
  intro t m
  exact basis_scoped _ (List.mem_filter.mp m).1

def cnf (s : List Name) (rows : List (Point p)) := meets (rows.map (exclude s))

theorem cnf_iff (s : List Name) (rows : List (Point p)) (v : Point p) :
    ¬ v.val (cnf s rows) ↔ ∃ u ∈ rows, Point.Above s v u := by
  rw [cnf,meets_iff,List.forall_mem_map,Classical.not_forall]
  simp only [Classical.not_imp,exclude_iff]

theorem cnf_scope (s : List Name) (rows : List (Point p)) : (cnf s rows).InScope s := by
  rw [cnf,meets_scope,List.forall_mem_map]
  exact fun u _ => exclude_scope s u

namespace Task
variable (D : Task p)

/-- At most one clause per observable cell, regardless of the number of
    rows that give rise to the cell. -/
def selected (f : Table p) (x : Name) (b : Bool) :=
  ((D.cells.filter fun c => c.output == x && f c == b).map (fun c => D.lookup c false))

def lower (f : Table p) : Terms p := fun x => dnf (D.visible x) (D.selected f x true)
def upper (f : Table p) : Terms p := fun x => cnf (D.visible x) (D.selected f x false)

theorem lower_scope (f : Table p) : D.Scoped (D.lower f) := by
  intro x _ y m
  exact ((D.mem_visible x y).mp (dnf_scope _ _ _ m)).1

theorem upper_scope (f : Table p) : D.Scoped (D.upper f) := by
  intro x _ y m
  exact ((D.mem_visible x y).mp (cnf_scope _ _ _ m)).1

theorem selected_iff (u : Point p) (f : Table p) (x : Name) (b : Bool) :
    u ∈ D.selected f x b ↔ x ∈ D.active ∧
      ∃ v ∈ D.rows, f (D.cell x v) = b ∧ D.lookup (D.cell x v) false = u := by
  constructor
  · intro mem
    obtain ⟨c,m,rfl⟩ := List.mem_map.mp mem
    obtain ⟨m,bit⟩ := List.mem_filter.mp m
    obtain ⟨y,my,v,mv,rfl⟩ := (D.mem_cells c).mp m
    simp only [Bool.and_eq_true,beq_iff_eq,cell] at bit
    obtain ⟨rfl,value⟩ := bit
    exact ⟨my,v,mv,value,rfl⟩
  · rintro ⟨mx,v,mv,bit,rfl⟩
    exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨D.reachable mx mv,
      Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr rfl,beq_iff_eq.mpr bit⟩⟩,rfl⟩

theorem observe (x : Name) (u : Point p) :
    Point.Same (D.visible x) (D.lookup (D.cell x u) false) u := by
  refine ⟨rfl,fun y m => ?_⟩
  obtain ⟨read,used⟩ := (D.mem_visible x y).mp m
  simp [lookup,cell,used,read]

theorem lower_iff (f : Table p) (x : Name) (v : Point p) :
    v.val (D.lower f x) ↔ x ∈ D.active ∧
      ∃ u ∈ D.rows, f (D.cell x u) ∧ Point.Above (D.visible x) u v := by
  rw [lower,dnf_iff]
  constructor
  · rintro ⟨w,m,up⟩
    obtain ⟨mx,u,mu,bit,rfl⟩ := (D.selected_iff ..).mp m
    exact ⟨mx,u,mu,bit,up.1,fun y my h => up.2 y my (by rwa [(D.observe x u).2 y my])⟩
  · rintro ⟨mx,u,mu,bit,up⟩
    exact ⟨_,(D.selected_iff ..).mpr ⟨mx,u,mu,bit,rfl⟩,up.1,
      fun y my h => up.2 y my (by rwa [← (D.observe x u).2 y my])⟩

theorem upper_iff (f : Table p) (x : Name) (v : Point p) :
    ¬ v.val (D.upper f x) ↔ x ∈ D.active ∧
      ∃ u ∈ D.rows, f (D.cell x u) = false ∧ Point.Above (D.visible x) v u := by
  rw [upper,cnf_iff]
  constructor
  · rintro ⟨w,m,up⟩
    obtain ⟨mx,u,mu,bit,rfl⟩ := (D.selected_iff ..).mp m
    exact ⟨mx,u,mu,bit,up.1,fun y my h => (D.observe x u).2 y my ▸ up.2 y my h⟩
  · rintro ⟨mx,u,mu,bit,up⟩
    exact ⟨_,(D.selected_iff ..).mpr ⟨mx,u,mu,bit,rfl⟩,up.1,
      fun y my h => ((D.observe x u).2 y my).symm ▸ up.2 y my h⟩

end Task
end InvarGenT.Lattice.Multi

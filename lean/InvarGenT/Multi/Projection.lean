import InvarGenT.Multi.Synthesize

/- Generate each kind of observation from its own inputs. Agreement
   includes every premise name, so a projected assignment extends to a
   complete row simply by choosing defaults for the missing names. -/
namespace InvarGenT.Lattice.Multi.Task
variable {p : Order} (D : Task p)

def context (xs : List Name) := unique (Point.names D.pre ++ xs)
def samples (xs : List Name) :=
  (Point.samples p (D.context xs)).filter fun v => v.check D.pre

theorem sampled {xs : List Name} {v : Point p} (m : v ∈ D.samples xs) :
    v.satisfies D.pre := (Point.check_iff ..).mp (List.mem_filter.mp m).2

theorem project (xs : List Name) (v : Point p) (h : v.satisfies D.pre) :
    ∃ u ∈ D.samples xs, Point.Same xs v u := by
  obtain ⟨u,m,same⟩ := v.sample (D.context xs)
  have pre := same.sub (ys:=Point.names D.pre) fun _ mem =>
    (mem_unique ..).mpr (List.mem_append_left _ mem)
  refine ⟨u,List.mem_filter.mpr ⟨m,?_⟩,
    same.sub (fun _ mem => (mem_unique ..).mpr (List.mem_append_right _ mem))⟩
  rw [← pre.check]
  exact (Point.check_iff ..).mpr h

/-- All cells of a given output use just its visible names together
    with the premise. -/
def projectedCells :=
  unique (D.active.flatMap fun x => (D.samples (D.visible x)).map (D.cell x))

theorem same_cells (c : Cell p) : c ∈ D.projectedCells ↔ c ∈ D.cells := by
  rw [projectedCells,mem_unique,D.mem_cells]
  constructor
  · intro m
    obtain ⟨x,hx,found⟩ := List.mem_flatMap.mp m
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp found
    obtain ⟨v,mv,same⟩ := D.representative u (D.sampled mu)
    exact ⟨x,hx,v,mv,(D.cell_eq ..).mpr (same.symm.sub
      fun _ h => ((D.mem_visible ..).mp h).2)⟩
  · rintro ⟨x,hx,u,mu,rfl⟩
    obtain ⟨v,mv,same⟩ := D.project (D.visible x) u (D.admitted mu)
    exact List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨v,mv,(D.cell_eq ..).mpr same.symm⟩⟩

/-- For a hidden leaf substitute its entire visible scope. Using only
    the public leaves of this comparison would lose information. -/
def depends : Tree p → List Name
  | .name x => if x ∈ D.hidden then D.visible x else [x]
  | .join l r | .meet l r => depends l ++ depends r
  | _ => []

def relevant (e : Edge p) := D.depends e.left ++ D.depends e.right

theorem dependencies {t : Tree p} (reads : ∀ x ∈ t.reads, x ∈ Point.names D.goals) :
    ∀ x ∈ D.depends t, x ∈ D.inputs := by
  induction t with
  | name y =>
    rw [depends]
    split
    · exact fun _ m => ((D.mem_visible ..).mp m).2
    · rename_i miss
      exact List.forall_mem_singleton.mpr (D.goal_covered _ (reads _ (.head _)) miss)
  | join l r ih jh | meet l r ih jh =>
    rw [Tree.reads,List.forall_mem_append] at reads
    exact List.forall_mem_append.mpr ⟨ih reads.1,jh reads.2⟩
  | _ => simp [depends]

theorem relevant_subset {e : Edge p} (m : e ∈ D.goals) : ∀ x ∈ D.relevant e, x ∈ D.inputs :=
  List.forall_mem_append.mpr
    ⟨D.dependencies fun _ h => List.mem_flatMap.mpr ⟨e,m,List.mem_append_left _ h⟩,
      D.dependencies fun _ h => List.mem_flatMap.mpr ⟨e,m,List.mem_append_right _ h⟩⟩

theorem translate_same {u v : Point p} (t : Tree p) (same : Point.Same (D.depends t) u v) :
    D.translate u t = D.translate v t := by
  induction t with
  | name x =>
    by_cases m : x ∈ D.hidden
    · rw [depends,if_pos m] at same
      simp only [translate,if_pos m,(D.cell_eq ..).mpr same]
    · rw [depends,if_neg m] at same
      simp only [translate,if_neg m,same.2 x (.head _)]
  | gen i => simp [translate,same.1]
  | join l r ih jh | meet l r ih jh =>
    rw [depends] at same
    rw [translate,translate,ih (same.sub (fun _ m => List.mem_append_left _ m)),
      jh (same.sub (fun _ m => List.mem_append_right _ m))]
  | _ => rfl

theorem requirement_same {u v : Point p} {e : Edge p} (same : Point.Same (D.relevant e) u v) :
    D.requirement u e = D.requirement v e := by
  rw [requirement,requirement,
    D.translate_same e.left (same.sub fun _ m => List.mem_append_left _ m),
    D.translate_same e.right (same.sub fun _ m => List.mem_append_right _ m)]

def projectedGoals :=
  D.goals.flatMap fun e => (D.samples (D.relevant e)).map (fun v => D.requirement v e)

theorem same_goals (q : Rule (Cell p)) : q ∈ D.projectedGoals ↔ q ∈ D.obligations := by
  constructor
  · intro m
    obtain ⟨e,me,found⟩ := List.mem_flatMap.mp m
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp found
    obtain ⟨v,mv,same⟩ := D.representative u (D.sampled mu)
    exact List.mem_flatMap.mpr ⟨v,mv,List.mem_map.mpr ⟨e,me,
      D.requirement_same (same.symm.sub (D.relevant_subset me))⟩⟩
  · intro m
    obtain ⟨u,mu,found⟩ := List.mem_flatMap.mp m
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp found
    obtain ⟨v,mv,same⟩ := D.project (D.relevant e) u (D.admitted mu)
    exact List.mem_flatMap.mpr ⟨e,me,List.mem_map.mpr ⟨v,mv,D.requirement_same same.symm⟩⟩

def sparse : System (Cell p) := ⟨links D.projectedCells ++ D.projectedGoals⟩

theorem same_rules (q : Rule (Cell p)) : q ∈ D.sparse.rules ↔ q ∈ D.system.rules := by
  simp only [sparse,system,List.mem_append,mem_links,same_goals,same_cells]

theorem sparse_iff (f : Table p) : D.sparse.Models f ↔ D.Good f := by
  rw [← system_iff]
  simp only [System.Models,same_rules]

theorem projected_cover : D.sparse.Covered D.projectedCells := by
  intro q m c h
  exact (D.same_cells _).mpr (D.cover _ ((D.same_rules _).mp m) c h)

theorem projected_dual_cover : D.sparse.dual.Covered D.projectedCells := by
  intro q m c h
  obtain ⟨r,mr,rfl⟩ := List.mem_map.mp m
  exact (D.same_cells _).mpr (D.dual_cover _
    (List.mem_map.mpr ⟨_,(D.same_rules _).mp mr,rfl⟩) c h)

def sparseSearch : Direction → Option (Table p)
  | .low => D.sparse.solve D.projectedCells
  | .high => D.sparse.downward D.projectedCells

theorem sparseSearch_iff (d : Direction) : (D.sparseSearch d).isSome ↔ ∃ f, D.Good f := by
  cases d with
  | low => simp only [sparseSearch,System.complete D.projected_cover,sparse_iff]
  | high => simp only [sparseSearch,System.downward_complete D.projected_dual_cover,sparse_iff]

theorem sparse_found {d : Direction} {f : Table p} (ok : D.sparseSearch d = some f) :
    D.Good f := by
  rw [← D.sparse_iff]
  cases d with
  | low => exact System.sound ok
  | high => exact System.downward_sound ok

def pick (f : Table p) (x : Name) (b : Bool) :=
  (D.projectedCells.filter fun c => c.output == x && f c == b).map (fun c => D.lookup c false)

theorem pick_iff (f : Table p) (x : Name) (b : Bool) (v : Point p) :
    v ∈ D.pick f x b ↔ v ∈ D.selected f x b := by
  simp only [pick,selected,List.mem_map,List.mem_filter,same_cells]

def initial (r : Reading) := ({D with goals := []} : Task p).live r

theorem initial_iff (r : Reading) : D.initial r ↔ r.Live D.pre :=
  ({D with goals := []} : Task p).live_iff r

end InvarGenT.Lattice.Multi.Task

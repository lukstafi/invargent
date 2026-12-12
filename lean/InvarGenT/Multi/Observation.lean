import InvarGenT.Multi.Rows

namespace InvarGenT.Lattice.Multi

/-- A Boolean unknown has an output name and one observable input.
    The list contains exactly the visible names set to true, in scope order.
    All witnesses can read the declared generators. -/
structure Cell (p : Order) where
  output : Name
  world : p.World
  positive : List Name
deriving DecidableEq

abbrev Table (p : Order) := Cell p → Bool

namespace Cell
variable {p : Order}

def Below (a b : Cell p) :=
  a.output = b.output ∧
  (∀ i : Fin p.k, a.world.val.getMsbD i → b.world.val.getMsbD i) ∧
  ∀ y ∈ a.positive, y ∈ b.positive

instance (a b : Cell p) : Decidable (a.Below b) := by
  unfold Below
  infer_instance

theorem refl (a : Cell p) : a.Below a := ⟨rfl,fun _ h => h,fun _ h => h⟩

theorem trans {a b c : Cell p} (h : a.Below b) (g : b.Below c) : a.Below c :=
  ⟨h.1.trans g.1,fun i bit => g.2.1 i (h.2.1 i bit),fun y m => g.2.2 y (h.2.2 y m)⟩

end Cell

namespace Task
variable {p : Order} (D : Task p)

def cell (x : Name) (v : Point p) : Cell p :=
  ⟨x,v.w,(D.visible x).filter v.env⟩

def cells := unique (D.active.flatMap fun x => D.rows.map (D.cell x))

theorem cells_nodup : D.cells.Nodup := nodup_unique _

theorem mem_cells (c : Cell p) :
    c ∈ D.cells ↔ ∃ x ∈ D.active, ∃ v ∈ D.rows, D.cell x v = c := by
  simp [cells,List.mem_flatMap]

theorem reachable {x : Name} {v : Point p} (hx : x ∈ D.active) (hv : v ∈ D.rows) :
    D.cell x v ∈ D.cells := (D.mem_cells _).mpr ⟨_,hx,_,hv,rfl⟩

theorem cell_below (x : Name) (u v : Point p) :
    (D.cell x u).Below (D.cell x v) ↔ Point.Above (D.visible x) u v := by
  constructor
  · rintro ⟨_,world,names⟩
    exact ⟨world, fun y m h => (List.mem_filter.mp (names y (List.mem_filter.mpr ⟨m,h⟩))).2⟩
  · rintro ⟨world,names⟩
    refine ⟨rfl,world, fun y h => ?_⟩
    obtain ⟨m,bit⟩ := List.mem_filter.mp h
    exact List.mem_filter.mpr ⟨m,names _ m bit⟩

theorem cell_eq (x : Name) (u v : Point p) :
    D.cell x u = D.cell x v ↔ Point.Same (D.visible x) u v := by
  constructor
  · intro h
    have up := (D.cell_below x u v).mp (h ▸ Cell.refl _)
    have down := (D.cell_below x v u).mp (h ▸ Cell.refl _)
    exact ⟨congrArg Cell.world h,fun y m => Bool.eq_iff_iff.mpr ⟨up.2 y m,down.2 y m⟩⟩
  · rintro ⟨world,names⟩
    simp only [cell,world, List.filter_congr names]

theorem cell_antisymm {a b : Cell p} (ma : a ∈ D.cells) (mb : b ∈ D.cells)
    (h : a.Below b) (g : b.Below a) : a = b := by
  obtain ⟨x,_,u,_,rfl⟩ := (D.mem_cells _).mp ma
  obtain ⟨y,_,v,_,rfl⟩ := (D.mem_cells _).mp mb
  have same : x = y := h.1
  subst y
  have up := (D.cell_below ..).mp h
  have down := (D.cell_below ..).mp g
  refine (D.cell_eq ..).mpr ⟨?_,fun y m => Bool.eq_iff_iff.mpr ⟨up.2 y m,down.2 y m⟩⟩
  apply Subtype.ext
  apply BitVec.eq_of_getMsbD_eq
  exact fun i hi => Bool.eq_iff_iff.mpr ⟨up.1 ⟨i,hi⟩,down.1 ⟨i,hi⟩⟩

def Coherent (f : Table p) :=
  ∀ a ∈ D.cells, ∀ b ∈ D.cells, a.Below b → f a → f b

def Gets (f : Table p) :=
  ∀ v ∈ D.rows, (D.write v (fun x => f (D.cell x v))).satisfies D.goals

def Good (f : Table p) := D.Coherent f ∧ D.Gets f

/-- A representative with a caller-chosen default on irrelevant names.
    The two extremes will give least and greatest term realizations. -/
def restrict (v : Point p) (b : Bool) : Point p :=
  ⟨v.w,fun y => if y ∈ D.inputs then v.env y else b⟩

def lookup (c : Cell p) (b : Bool) : Point p :=
  ⟨c.world,fun y => if y ∈ D.inputs then decide (y ∈ c.positive) else b⟩

def tabulate (b : Bool) (t : Terms p) : Table p :=
  fun c => (D.lookup c b).val (t c.output)

theorem restrict_same (v : Point p) (b : Bool) : Point.Same D.inputs (D.restrict v b) v :=
  ⟨rfl,fun _ m => if_pos m⟩

theorem tabulate_at {t : Terms p} (sc : D.Scoped t) {x : Name} (hx : x ∈ D.hidden)
    (b : Bool) (v : Point p) :
    D.tabulate b t (D.cell x v) = (D.restrict v b).val (t x) := by
  apply Point.Same.agree _ _ (sc x hx)
  refine ⟨rfl,fun y m => ?_⟩
  by_cases used : y ∈ D.inputs
  · simp [lookup,cell,restrict,used,m]
  · simp [lookup,restrict,used]

theorem active_cell {a : Cell p} (m : a ∈ D.cells) : a.output ∈ D.active := by
  obtain ⟨_,hx,_,_,rfl⟩ := (D.mem_cells _).mp m
  exact hx

theorem tabulate_coherent (b : Bool) {t : Terms p} (sc : D.Scoped t) :
    D.Coherent (D.tabulate b t) := by
  intro a ma c _ h yes
  have up : Point.Above (D.available a.output) (D.lookup a b) (D.lookup c b) := by
    refine ⟨h.2.1,fun y _ => ?_⟩
    by_cases used : y ∈ D.inputs
    · simpa [lookup,used] using h.2.2 y
    · simp [lookup,used]
  unfold tabulate at *
  rw [← h.1]
  exact Point.up up (sc _ ((D.mem_active _).mp (D.active_cell ma)).1) yes

theorem tabulate_good (b : Bool) {t : Terms p} (sc : D.Scoped t) (works : D.Local t) :
    D.Good (D.tabulate b t) := by
  refine ⟨D.tabulate_coherent b sc,fun v m => ?_⟩
  have same := D.restrict_same v b
  have pre : (D.restrict v b).satisfies D.pre := by
    rw [← Point.check_iff, (same.sub D.pre_covered).check, Point.check_iff]
    exact D.admitted m
  exact (D.same_result same (f := fun x => (D.restrict v b).val (t x))
    (fun x hx => (D.tabulate_at sc ((D.mem_active x).mp hx).1 b v).symm)).mp (works _ pre)

end Task
end InvarGenT.Lattice.Multi

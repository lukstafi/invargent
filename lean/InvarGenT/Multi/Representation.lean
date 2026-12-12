import InvarGenT.Multi.Extension

namespace InvarGenT.Lattice.Multi.Task
open Search
variable {p : Order} (D : Task p) {t : Terms p} {f : Table p}

def Realizes (t : Terms p) (f : Table p) :=
  ∀ x ∈ D.active, ∀ v ∈ D.rows, v.val (t x) = f (D.cell x v)

def Reduced (t : Terms p) := ∀ x, (t x).InScope (D.visible x)

theorem reduced_scoped (h : D.Reduced t) : D.Scoped t :=
  fun x _ _ m => ((D.mem_visible ..).mp (h x _ m)).1

theorem lower_reduced (f : Table p) : D.Reduced (D.lower f) :=
  fun _ => dnf_scope _ _
theorem upper_reduced (f : Table p) : D.Reduced (D.upper f) :=
  fun _ => cnf_scope _ _

theorem lower_realizes (ok : D.Coherent f) : D.Realizes (D.lower f) f := by
  intro x hx v mv
  rw [Bool.eq_iff_iff,lower_iff]
  constructor
  · rintro ⟨_,u,mu,yes,above⟩
    exact ok _ (D.reachable hx mu) _ (D.reachable hx mv) ((D.cell_below ..).mpr above) yes
  · intro yes
    exact ⟨hx,v,mv,yes,(D.cell_below ..).mp (Cell.refl _)⟩

theorem upper_realizes (ok : D.Coherent f) : D.Realizes (D.upper f) f := by
  intro x hx v mv
  rw [Bool.eq_iff_iff]
  suffices h : (¬ v.val (D.upper f x) ↔ ¬ f (D.cell x v)) from by
    simpa only [Classical.not_not] using not_congr h
  rw [upper_iff]
  constructor
  · rintro ⟨_,u,mu,no,above⟩ yes
    exact Bool.eq_false_iff.mp no
      (ok _ (D.reachable hx mv) _ (D.reachable hx mu) ((D.cell_below ..).mpr above) yes)
  · intro no
    exact ⟨hx,v,mv,Bool.eq_false_iff.mpr no,(D.cell_below ..).mp (Cell.refl _)⟩

/-- The order implications are exactly the price of expressing the table
    by uniformly scoped lattice terms. No equations between outputs
    need to be imposed here. Those belong to the row obligations. -/
theorem coherent_iff (f : Table p) :
    D.Coherent f ↔ ∃ t, D.Reduced t ∧ D.Realizes t f := by
  refine ⟨fun ok => ⟨_,D.lower_reduced _,D.lower_realizes ok⟩, ?_⟩
  rintro ⟨t,sc,hit⟩ a ma b mb le
  obtain ⟨x,hx,v,mv,rfl⟩ := (D.mem_cells _).mp ma
  obtain ⟨y,_,u,mu,rfl⟩ := (D.mem_cells _).mp mb
  have same : x = y := le.1
  subst y
  rw [← hit x hx v mv,← hit x hx u mu]
  exact Point.up ((D.cell_below ..).mp le) (sc x)

theorem realizes_iff (sc : D.Reduced t) (hit : D.Realizes t f) : D.Gets f ↔ D.Local t := by
  constructor
  · intro ok v pre
    obtain ⟨u,mu,same⟩ := D.representative v pre
    refine (D.same_result same (g := fun x => f (D.cell x u)) ?_).mpr (ok u mu)
    intro x hx
    apply Eq.trans _ (hit _ hx _ mu)
    exact same.agree _ fun y m => ((D.mem_visible ..).mp (sc x y m)).2
  · intro ok v mv
    have agree : Point.Same D.inputs v v := ⟨rfl,fun _ _ => rfl⟩
    exact (D.same_result agree (f := fun x => v.val (t x))
      (fun x hx => hit _ hx _ mv)).mp (ok v (D.admitted mv))

theorem lower_local (h : D.Good f) : D.Local (D.lower f) :=
  (D.realizes_iff (D.lower_reduced _) (D.lower_realizes h.1)).mp h.2

theorem upper_local (h : D.Good f) : D.Local (D.upper f) :=
  (D.realizes_iff (D.upper_reduced _) (D.upper_realizes h.1)).mp h.2

theorem good_iff {r : Reading} (live : r.Live D.pre) (f : Table p) :
    D.Good f ↔ ∃ t, D.Reduced t ∧ D.Realizes t f ∧ D.Works r t := by
  rw [Good,coherent_iff]
  constructor
  · rintro ⟨⟨t,sc,hit⟩,ok⟩
    exact ⟨t,sc,hit,(D.local_iff live _).mp ((D.realizes_iff sc hit).mp ok)⟩
  · rintro ⟨t,sc,hit,ok⟩
    exact ⟨⟨t,sc,hit⟩, (D.realizes_iff sc hit).mpr ((D.local_iff live _).mpr ok)⟩

/-- Feasibility is the only step sensitive to which generator exclusions
    the model class enforces. The table is identical for both readings. -/
theorem table_iff (r : Reading) :
    D.Solvable r ↔ ¬ r.Live D.pre ∨ ∃ f, D.Good f := by
  by_cases live : r.Live D.pre
  · rw [or_iff_right (fun no => no live)]
    constructor
    · rintro ⟨t,sc,h⟩
      exact ⟨_, D.tabulate_good false sc ((D.local_iff live _).mpr h)⟩
    · rintro ⟨f,h⟩
      exact ⟨_,D.lower_scope f,(D.local_iff live _).mp (D.lower_local h)⟩
  · exact iff_of_true ⟨_,D.default_scoped,D.vacuous live _⟩ (.inl live)

theorem no_irrelevant (r : Reading) (yes : D.Solvable r) :
    ∃ t, D.Reduced t ∧ D.Works r t := by
  by_cases live : r.Live D.pre
  · obtain ⟨f,ok⟩ := ((D.table_iff r).mp yes).resolve_left (fun no => no live)
    exact ⟨_,D.lower_reduced f,(D.local_iff live _).mp (D.lower_local ok)⟩
  · exact ⟨fun _ => .bot,by simp [Reduced,Tree.InScope,Tree.reads],D.vacuous live _⟩

end InvarGenT.Lattice.Multi.Task

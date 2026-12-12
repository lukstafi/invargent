import InvarGenT.Multi.Representation

namespace InvarGenT.Lattice.Multi.Task
variable {p : Order} (D : Task p) {a b : Cell p}

/-- Tabulating a reduced realization recovers all the original entries.
    The default for unused names is irrelevant. -/
theorem roundtrip {t : Terms p} {f : Table p}
    (sc : D.Reduced t) (hit : D.Realizes t f) (ma : a ∈ D.cells) (defaultBit : Bool) :
    D.tabulate defaultBit t a = f a := by
  obtain ⟨x,hx,v,mv,rfl⟩ := (D.mem_cells a).mp ma
  rw [D.tabulate_at (D.reduced_scoped sc) ((D.mem_active _).mp hx).1]
  exact ((D.restrict_same v defaultBit).agree _ (fun y m =>
    ((D.mem_visible ..).mp (sc x y m)).2)).trans (hit _ hx _ mv)

/-- Extend a partial labeling. Only a positive cell below a negative
    cell can prevent a simultaneous realization of the labels. -/
theorem extend_iff (positive negative : List (Cell p))
    (pos : ∀ c ∈ positive, c ∈ D.cells) (neg : ∀ c ∈ negative, c ∈ D.cells) :
    (∃ t, D.Reduced t ∧ (∀ c ∈ positive, D.tabulate false t c) ∧
        ∀ c ∈ negative, ¬ D.tabulate false t c) ↔
      ∀ c ∈ positive, ∀ e ∈ negative, ¬ c.Below e := by
  constructor
  · rintro ⟨t,sc,on,off⟩ c mc e me h
    exact off e me (D.tabulate_coherent _ (D.reduced_scoped sc)
      _ (pos c mc) _ (neg e me) h (on c mc))
  · intro no
    let f : Table p := fun c => positive.any (fun a => decide (a.Below c))
    have coherent : D.Coherent f := by
      intro c _ e _ le hit
      obtain ⟨x,mx,yes⟩ := List.any_eq_true.mp hit
      exact List.any_eq_true.mpr ⟨_,mx,decide_eq_true (Cell.trans (of_decide_eq_true yes) le)⟩
    obtain ⟨t,sc,hit⟩ := (D.coherent_iff _).mp coherent
    refine ⟨t,sc,fun c m => ?_,fun c m => ?_⟩
    · rw [D.roundtrip sc hit (pos _ m)]
      exact List.any_eq_true.mpr ⟨_,m,decide_eq_true (Cell.refl _)⟩
    · rw [D.roundtrip sc hit (neg _ m)]
      intro on
      obtain ⟨x,mx,yes⟩ := List.any_eq_true.mp on
      exact no _ mx _ m (of_decide_eq_true yes)

/-- The implication order is exact before imposing the goal edges. -/
theorem forces_iff (ma : a ∈ D.cells) (mb : b ∈ D.cells) :
    a.Below b ↔ ∀ t, D.Reduced t → D.tabulate false t a → D.tabulate false t b := by
  constructor
  · exact fun le _ sc => D.tabulate_coherent _ (D.reduced_scoped sc) a ma b mb le
  · intro h
    apply Classical.byContradiction
    intro no
    obtain ⟨t,sc,on,off⟩ := (D.extend_iff [a] [b] (by simp [ma]) (by simp [mb])).mpr
      (by simp [no])
    exact off _ (.head _) (h t sc (on _ (.head _)))

/-- No two different cells can be identified while preserving all
    observable behaviors of scoped terms. -/
theorem distinguish (ma : a ∈ D.cells) (mb : b ∈ D.cells) :
    a = b ↔ ∀ t, D.Reduced t → D.tabulate false t a = D.tabulate false t b := by
  constructor
  · exact fun eq _ _ => by rw [eq]
  · intro h
    exact D.cell_antisymm ma mb
      ((D.forces_iff ma mb).mpr fun t sc => (Bool.eq_iff_iff.mp (h t sc)).mp)
      ((D.forces_iff mb ma).mpr fun t sc => (Bool.eq_iff_iff.mp (h t sc)).mpr)

end InvarGenT.Lattice.Multi.Task

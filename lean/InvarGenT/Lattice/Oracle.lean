import InvarGenT.Lattice.Propositional

namespace InvarGenT.Lattice
variable {p : Order}

/-- Each fixed row is a principal assignment on the constants.
    The additional row can be any up-set satisfying the premise. -/
def Principal (p : Order) (i : Fin p.k) (v : Point p) :=
  ∀ j < p.k, v.w.val.getMsbD j = p.le i j

def Live (es : List (Edge p)) :=
  (∀ i, ∃ v : Point p, Principal p i v ∧ v.satisfies es) ∧ ∃ v : Point p, v.satisfies es

theorem live {es : List (Edge p)} (h : Satisfiable es) : Live es := by
  obtain ⟨a,n,ρ,ok⟩ := h
  let xs := es.flatMap (Edge.sites a ρ)
  constructor
  · intro i
    obtain ⟨c,hc,pr⟩ := a.principal n i xs
    refine ⟨a.point ρ c,fun j hj => ?_,a.point_holds ρ ok hc⟩
    exact (read_bits hj (fun j => c.point (a.g j))).trans (pr j hj)
  · obtain ⟨c,hc⟩ := a.some_cut xs
    exact ⟨_,a.point_holds ρ ok hc⟩

theorem Point.join_at {I : Type} [Inhabited I] (f : I → Point p) (js : List Nat) (r : I) :
    (show I → Bool from (product f).d.sup (product f).g js) r ↔
      ∃ j ∈ js, (f r).w.val.getMsbD j := by
  induction js with
  | nil => simp [DL.sup,product,cube]
  | cons j js ih =>
    change ((f r).w.val.getMsbD j || _) = true ↔ _
    rw [Bool.or_eq_true]
    exact (or_congr_right ih).trans (by simp)

theorem assemble {es : List (Edge p)} (h : Live es) {v : Point p} (ok : v.satisfies es) :
    ∃ f : Option (Fin p.k) → Point p, f none = v ∧
      (Point.product f).Negative ∧ Satisfies (Point.product f) (Point.assignment f) es := by
  let f : Option (Fin p.k) → Point p
    | none => v
    | some i => (h.1 i).choose
  have each (i : Fin p.k) : Principal p i (f (some i)) := (h.1 i).choose_spec.1
  refine ⟨f,rfl,?_,Point.combine _ ?_⟩
  · intro i hi js valid le
    let r := some (⟨i,hi⟩ : Fin p.k)
    obtain ⟨j,m,b⟩ := (Point.join_at f js r).mp
      (le r ((each ⟨i,hi⟩ i hi).trans (p.refl i hi)))
    exact ⟨j,m,(each ⟨i,hi⟩ j (valid j m)).symm.trans b⟩
  · intro i
    cases i with
    | none => exact ok
    | some i => exact (h.1 i).choose_spec.2

theorem live_iff (es : List (Edge p)) : Satisfiable es ↔ Live es := by
  refine ⟨live,fun h => ?_⟩
  obtain ⟨_,_,n,s⟩ := assemble h h.2.choose_spec
  exact ⟨_,n,_,s⟩

/-- Propositional implication alone suffices once the premise has
    passed all its principal satisfiability checks. -/
theorem prop_iff {es : List (Edge p)} (h : Satisfiable es) (e : Edge p) :
    Entails es e ↔ ∀ v : Point p, v.satisfies es → e.holds v.atBit v.env := by
  constructor
  · intro yes v ok
    obtain ⟨f,hf,n,s⟩ := assemble (live h) ok
    have z := (Point.edge f e).mp (yes _ n _ s) none
    rwa [hf] at z
  · intro all a _ ρ ok
    apply Classical.byContradiction
    intro no
    obtain ⟨v,yes,miss⟩ := a.distinguish ρ ok e no
    exact miss (all v yes)

end InvarGenT.Lattice

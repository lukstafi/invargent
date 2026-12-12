import InvarGenT.Lattice.Product

namespace InvarGenT.Lattice.Pair
variable {p : Order}

abbrev Slot (p : Order) := Option (Fin p.k)
abbrev Row (p : Order) := Fin p.k × Slot p × Slot p

def term : Slot p → Tree p
  | none => .bot
  | some j => .gen j

def hit (i : Fin p.k) : Slot p → Bool
  | none => false
  | some j => p.le i j

def excluded : Row p → Bool
  | (i,j,k) => !(hit (p := p) i j || hit (p := p) i k)

def edge : Row p → Edge p
  | (i,j,k) => ⟨.gen i,.join (term j) (term k)⟩

theorem binary_iff (a : Model p) (ρ : Name → a.d.V) :
    a.Binary ↔ ∀ r : Row p, excluded r → ¬(edge r).holds a ρ := by
  have botR (x : a.d.V) : a.d.join x a.d.bot = x :=
    a.d.antisymm ((a.d.upper ..).mpr ⟨a.d.refl _,a.d.least _⟩) (a.d.joinL ..)
  have botL (x : a.d.V) : a.d.join a.d.bot x = x :=
    a.d.antisymm ((a.d.upper ..).mpr ⟨a.d.least _,a.d.refl _⟩) (a.d.joinR ..)
  constructor
  · rintro ⟨nz,h,g⟩ ⟨i,j,k⟩
    cases j <;> cases k <;> simp [edge,excluded,term,hit,Edge.holds,Tree.eval,botR,botL]
    · exact nz i
    · exact fun no le => (Bool.eq_false_iff.mp no) (h _ _ le)
    · exact fun no le => (Bool.eq_false_iff.mp no) (h _ _ le)
    · exact fun n m le => (g _ _ _ le).elim (Bool.eq_false_iff.mp n) (Bool.eq_false_iff.mp m)
  · intro h
    refine ⟨fun i => ?_, fun i j le => ?_,fun i j l le => ?_⟩
    · simpa [edge,term,Edge.holds,Tree.eval,botR] using h (i,none,none) rfl
    · apply Classical.byContradiction
      intro no
      apply h (i,some j,none) (by simp [excluded,hit,no])
      simpa [edge,term,Edge.holds,Tree.eval,botR] using le
    · apply Classical.byContradiction
      intro no
      exact h (i,some j,some l) (by simpa [excluded,hit] using no) le

end InvarGenT.Lattice.Pair

namespace InvarGenT.Lattice.Pair
variable {p : Order}

def Sat (es : List (Edge p)) := ∃ a : Model p, a.Binary ∧ ∃ ρ, Satisfies a ρ es

def Valid (es : List (Edge p)) (e : Edge p) :=
  ∀ a : Model p, a.Binary → ∀ ρ, Satisfies a ρ es → e.holds a ρ

def Refutes (es : List (Edge p)) (e : Edge p) :=
  ∃ v : Point p, v.satisfies es ∧ ¬e.holds v.atBit v.env

def Tests (es : List (Edge p)) :=
  ∀ r : Row p, excluded r → Refutes es (edge r)

theorem tests_of_sat {es : List (Edge p)} (yes : Sat es) :
    Tests es ∧ ∃ v : Point p, v.satisfies es := by
  obtain ⟨a,h,ρ,ok⟩ := yes
  obtain ⟨c,d⟩ := a.some_cut (es.flatMap (Edge.sites a ρ))
  exact ⟨fun r no => a.distinguish ρ ok (edge r) ((binary_iff a ρ).mp h r no),
    a.point ρ c,a.point_holds ρ ok d⟩

/-- One row per generator and pair of exclusions, plus one free
    row for a possible counterexample or a nontriviality witness. -/
theorem product {es : List (Edge p)} (h : Tests es) {v : Point p} (ok : v.satisfies es) :
    ∃ f : Option (Row p) → Point p, f none = v ∧
      (Point.product f).Binary ∧ Satisfies (Point.product f) (Point.assignment f) es := by
  have fill (r : Row p) : ∃ u : Point p, u.satisfies es ∧
      (excluded r → ¬(edge r).holds u.atBit u.env) := by
    by_cases bad : excluded r
    · obtain ⟨u,s,t⟩ := h r bad
      exact ⟨u,s,fun _ => t⟩
    · exact ⟨v,ok,fun q => (bad q).elim⟩
  let f : Option (Row p) → Point p
    | none => v
    | some r => (fill r).choose
  refine ⟨f,rfl,(binary_iff _ (Point.assignment f)).mpr ?_,Point.combine _ ?_⟩
  · intro r bad incl
    exact (fill r).choose_spec.2 bad ((Point.edge f _).mp incl (some r))
  · intro r
    cases r with
    | none => exact ok
    | some r => exact (fill r).choose_spec.1

theorem sat_iff (es : List (Edge p)) :
    Sat es ↔ Tests es ∧ ∃ v : Point p, v.satisfies es := by
  refine ⟨tests_of_sat,?_⟩
  rintro ⟨h,v,ok⟩
  obtain ⟨f,_,b,s⟩ := product h ok
  exact ⟨_,b,_,s⟩

theorem invalid_iff (es : List (Edge p)) (e : Edge p) :
    ¬Valid es e ↔ Tests es ∧ Refutes es e := by
  constructor
  · intro no
    unfold Valid at no
    obtain ⟨a,h⟩ := Classical.not_forall.mp no
    obtain ⟨b,fail⟩ := Classical.not_imp.mp h
    obtain ⟨ρ,fail⟩ := Classical.not_forall.mp fail
    obtain ⟨ok,miss⟩ := Classical.not_imp.mp fail
    exact ⟨(tests_of_sat ⟨a,b,ρ,ok⟩).1,a.distinguish ρ ok e miss⟩
  · rintro ⟨h,v,ok,miss⟩ yes
    obtain ⟨f,eq,b,s⟩ := product h ok
    have atBit := (Point.edge f e).mp (yes _ b _ s) none
    rw [eq] at atBit
    contradiction

end InvarGenT.Lattice.Pair

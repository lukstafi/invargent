import InvarGenT.Lattice.Monotone

namespace InvarGenT.Lattice.Search
variable {p : Order} {es gs : List (Edge p)} {x : Name} {scope : List Name}

def candidate (es gs : List (Edge p)) (x : Name) (scope : List Name) :=
  dnf scope (positives es gs x scope)

theorem least {t : Tree p} (sc : t.InScope scope) (works : Local es gs x t) (v : Point p)
    (yes : v.val (candidate es gs x scope)) : v.val t := by
  obtain ⟨u,m,h⟩ := (dnf_iff ..).mp yes
  obtain ⟨pre,no⟩ := (forced_iff ..).mp (List.mem_filter.mp m).2
  apply Point.up h sc
  specialize works u pre
  cases eq : u.val t with
  | true => rfl
  | false => rw [eq] at works; contradiction

theorem enough {t : Tree p} (sc : t.InScope scope) (works : Local es gs x t) :
    Local es gs x (candidate es gs x scope) := by
  intro v pre
  cases eq : v.val (candidate es gs x scope) with
  | true =>
    have high := least sc works v eq
    specialize works v pre
    rw [high] at works
    exact works
  | false =>
    apply Classical.byContradiction
    intro miss
    have h := representative es gs x scope v ((forced_iff ..).mpr ⟨pre,miss⟩)
    exact (Bool.eq_false_iff.mp eq) ((dnf_iff ..).mpr h)

def ExistsTerm (es gs : List (Edge p)) (x : Name) (scope : List Name) :=
  ∃ t, Tree.InScope (p := p) scope t ∧ Works es gs x t

theorem candidate_iff (es gs : List (Edge p)) (x : Name) (scope : List Name) :
    validate es gs x (candidate es gs x scope) ↔ ExistsTerm es gs x scope := by
  rw [validate_iff]
  constructor
  · exact fun h => ⟨_,dnf_scope _ _,h⟩
  · rintro ⟨t,s,h⟩
    by_cases live : Satisfiable es
    · exact (local_iff _ _ _ live _).mp (enough s ((local_iff _ _ _ live _).mpr h))
    · exact fun a n ρ pre => (live ⟨a,n,ρ,pre⟩).elim

def synthesize (es gs : List (Edge p)) (x : Name) (scope : List Name) : Option (Tree p) :=
  let t := candidate es gs x scope
  if validate es gs x t then some t else none

theorem synthesize_iff (es gs : List (Edge p)) (x : Name) (scope : List Name) :
    (synthesize es gs x scope).isSome ↔ ExistsTerm es gs x scope := by
  simp [synthesize,← candidate_iff]

theorem sound {t : Tree p} (yes : synthesize es gs x scope = some t) :
    t.InScope scope ∧ Works es gs x t := by
  simp [synthesize] at yes
  obtain ⟨h,rfl⟩ := yes
  exact ⟨dnf_scope _ _,(validate_iff ..).mp h⟩

end InvarGenT.Lattice.Search

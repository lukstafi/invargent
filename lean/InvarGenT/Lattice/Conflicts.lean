import InvarGenT.Lattice.Least

namespace InvarGenT.Lattice.Search
variable {p : Order} {es gs : List (Edge p)} {x : Name} {scope : List Name}

/-- Two rows suffice to refute the existence of any scoped witness.
    At the lower row false fails. At the upper row true fails. -/
def Conflict (es gs : List (Edge p)) (x : Name) (scope : List Name) :=
  ∃ u v : Point p, Point.Above scope u v ∧ u.satisfies es ∧ v.satisfies es ∧
    ¬(u.put x false).satisfies gs ∧ ¬(v.put x true).satisfies gs

theorem impossible (h : Satisfiable es) (bad : Conflict es gs x scope) :
    ¬ExistsTerm es gs x scope := by
  obtain ⟨u,v,above,left,right,no,yes⟩ := bad
  rintro ⟨t,s,works⟩
  have every := (local_iff es gs x h t).mpr works
  have low := every u left
  have high := every v right
  have hit : u.val t := by
    cases eq : u.val t with
    | true => rfl
    | false => rw [eq] at low; contradiction
  rw [Point.up above s hit] at high
  contradiction

theorem obstruction (bad : ¬ExistsTerm es gs x scope) : Satisfiable es ∧ Conflict es gs x scope := by
  let t := candidate es gs x scope
  have live : Satisfiable es := by
    apply Classical.byContradiction
    intro no
    exact bad ⟨t,dnf_scope _ _,fun a n ρ ok => (no ⟨a,n,ρ,ok⟩).elim⟩
  have fail : ¬Local es gs x t :=
    fun h => bad ⟨t,dnf_scope _ _,(local_iff _ _ _ live t).mp h⟩
  obtain ⟨v,h⟩ := Classical.not_forall.mp fail
  obtain ⟨pre,no⟩ := Classical.not_imp.mp h
  have hit : v.val t := by
    cases e : v.val t with
    | true => rfl
    | false =>
      rw [e] at no
      have force := (forced_iff ..).mpr ⟨pre,no⟩
      exact (Bool.eq_false_iff.mp e
        ((dnf_iff ..).mpr (representative es gs x scope v force))).elim
  rw [hit] at no
  obtain ⟨u,mem,le⟩ := (dnf_iff ..).mp hit
  obtain ⟨left,yes⟩ := (forced_iff ..).mp (List.mem_filter.mp mem).2
  exact ⟨live,u,v,le,left,pre,yes,no⟩

theorem conflict_iff (es gs : List (Edge p)) (x : Name) (scope : List Name) :
    ¬ExistsTerm es gs x scope ↔ Satisfiable es ∧ Conflict es gs x scope :=
  ⟨obstruction,fun h => impossible h.1 h.2⟩

/-- Refutation after substitution only needs Boolean implication on
    each edge. An inconsistent premise permits the bottom term. -/
def quick (es gs : List (Edge p)) (x : Name) (s : List Name) :=
  if sat es then
    let t := candidate es gs x s
    if gs.any (fun e => refute es (bind x t e)) then none else some t
  else some Tree.bot

theorem fast_iff (es gs : List (Edge p)) (x : Name) (s : List Name) :
    (quick es gs x s).isSome ↔ ExistsTerm es gs x s := by
  unfold quick
  split
  · rename_i h
    rw [← candidate_iff,validate_iff,← local_iff _ _ _ ((sat_iff _).mp h)]
    let t := candidate es gs x s
    have test : gs.any (fun e => refute es (bind x t e)) ↔ ¬Local es gs x t := by
      simp only [List.any_eq_true,refute_iff]
      constructor
      · rintro ⟨e,m,v,pre,no⟩ localOk
        exact no ((bind_iff _ v.atBit _ _ _).mpr (localOk v pre e m))
      · intro fail
        obtain ⟨v,f⟩ := Classical.not_forall.mp fail
        obtain ⟨pre,f⟩ := Classical.not_imp.mp f
        obtain ⟨e,f⟩ := Classical.not_forall.mp f
        obtain ⟨m,bad⟩ := Classical.not_imp.mp f
        exact ⟨e,m,v,pre,fun ok => bad ((bind_iff _ v.atBit _ _ _).mp ok)⟩
    simp [t] at test
    simp [test]
  · rename_i no
    exact iff_of_true rfl ⟨.bot,by simp [Tree.InScope,Tree.reads],
      fun a n ρ ok => (no ((sat_iff _).mpr ⟨a,n,ρ,ok⟩)).elim⟩

end InvarGenT.Lattice.Search

namespace InvarGenT.Lattice.Search
variable {p : Order} {es gs : List (Edge p)} {x : Name} {scope : List Name}

theorem quick_sound {t : Tree p} (eq : quick es gs x scope = some t) :
    t.InScope scope ∧ Works es gs x t := by
  have someTerm : ExistsTerm es gs x scope := (fast_iff ..).mp (by rw [eq]; rfl)
  unfold quick at eq
  split at eq
  · dsimp only at eq
    split at eq
    · contradiction
    · cases eq; exact ⟨dnf_scope _ _,(validate_iff ..).mp ((candidate_iff ..).mpr someTerm)⟩
  · rename_i no
    cases eq
    exact ⟨by simp [Tree.InScope,Tree.reads],
      fun a n ρ ok => (no ((sat_iff _).mpr ⟨a,n,ρ,ok⟩)).elim⟩

end InvarGenT.Lattice.Search

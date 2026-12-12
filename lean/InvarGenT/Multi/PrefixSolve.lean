import InvarGenT.Multi.PrefixBounds

/- The actual solver returns the optimal shared and separate syntax
   on the prefix family. -/
namespace InvarGenT.Lattice.Multi.Prefixes
open Chain Task

private theorem final_public (n i : Nat) : term n ≠ .name (out i) := by
  intro eq
  have hit : out i ∈ (term n).reads := by rw [eq]; exact .head _
  rw [reads] at hit
  obtain ⟨j,_,e⟩ := List.mem_map.mp hit
  unfold key out at e
  omega

private theorem select {xs : List Nat} (nd : xs.Nodup) {i : Nat} (m : i ∈ xs) :
    xs.filter (fun j => decide (j = i)) = [i] := by
  induction xs with
  | nil => contradiction
  | cons j xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp m with rfl | tail
    · have none : xs.filter (fun j => decide (j = i)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx h
        exact fresh ((of_decide_eq_true h) ▸ hx)
      simp [List.filter_cons,none]
    · rw [List.filter_cons_of_neg,ih rest tail]
      exact fun h => fresh ((of_decide_eq_true h).symm ▸ tail)

theorem zero (n : Nat) : (task n).template .low (out 0) = .bot := by
  have no : (task n).sources .low (out 0) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro s m
    obtain ⟨_,e,me,eq,rfl⟩ := ((task n).sources_iff ..).mp m
    rcases List.mem_cons.mp me with rfl | rest
    · exact final_public n 0 eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp rest
    change Tree.name (p:=plain) (out (i+1)) = .name (out 0) at eq
    injection eq with e
    change 2 * (i+1) = 2 * 0 at e
    omega
  rw [template,no]
  rfl

theorem successor {n i : Nat} (lt : i < n) :
    (task n).template .low (out (i+1)) = .join (.name (out i)) (.name (key i)) := by
  rw [template,sources,if_pos (hid lt)]
  change Normal.chain _ (((⟨.name (out n),term n⟩ :: (List.range n).map feed).filter
    (fun e => Direction.low.head e == .name (out (i+1)))).map Direction.low.body) = _
  rw [List.filter_cons_of_neg,List.filter_map]
  · have eq (j : Nat) (_ : j ∈ List.range n) :
        (fun e => Direction.low.head e == .name (out (i+1))) (feed j) = decide (j = i) := by
      rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]
      change Tree.name (p:=plain) (out (j+1)) = .name (out (i+1)) ↔ j = i
      constructor
      · intro e
        injection e with a
        change 2 * (j+1) = 2 * (i+1) at a
        omega
      · intro e; rw [e]
    rw [List.filter_congr (p:=(fun e => Direction.low.head e == .name (out (i+1))) ∘ feed)
      (q:=fun j => decide (j=i)) eq,select List.nodup_range (List.mem_range.mpr lt)]
    rfl
  · rw [beq_iff_eq]
    exact final_public _ _

theorem single_use (n : Nat) : (task n).SingleUse .low 2 := by
  intro x m
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
  have le := Nat.le_of_lt_succ (List.mem_range.mp hi)
  cases i with
  | zero => simp [zero,copies,treeNodes]
  | succ i =>
    rw [successor le]
    simp [copies,hid (Nat.le_of_lt le),pub,treeNodes]

theorem trim_join (i : Nat) :
    Trim.combine false (term i) (.name (key i)) = term (i+1) := by
  cases i with
  | zero => rfl
  | succ i => cases i <;> simp [Trim.combine,term]

theorem exact_term {n i steps : Nat} (le : i ≤ n) (enough : i ≤ steps) :
    Trim.trim ((task n).rounds .low steps (out i)) = term i := by
  induction steps generalizing i with
  | zero =>
    have eq : i = 0 := by omega
    subst i; rfl
  | succ steps ih =>
    rw [rounds,advance_template]
    cases i with
    | zero => rw [zero]; rfl
    | succ i =>
      have prev := Nat.le_of_lt le
      rw [successor le,subst,subst,subst,if_pos (hid prev),if_neg (pub n i)]
      rw [Trim.trim,ih prev (by omega)]
      exact trim_join i

theorem computes (n : Nat) (r : Reading) (budget : Nat) :
    ∃ t, (task n).solve r budget = some t ∧ (task n).Solution r t ∧
      ∀ i ≤ n, t (out i) = term i := by
  let D := task n
  obtain ⟨t,yes⟩ := Option.isSome_iff_exists.mp
    ((D.solve_iff r budget).mpr ⟨_,solution n r⟩)
  refine ⟨t,yes,D.solve_sound yes,?_⟩
  rw [solve,shortcut,if_pos (direct n)] at yes
  change (if D.verify r (D.trimmed .low) then some (D.trimmed .low) else none) = some t at yes
  split at yes <;> cases yes
  intro i le
  apply exact_term le
  simp [D,task]
  omega

/-- One returned tuple simultaneously attains both minima. -/
theorem optimal {n : Nat} (pos : 0 < n) (r : Reading) (budget : Nat) :
    ∃ t, (task n).solve r budget = some t ∧ (task n).Solution r t ∧
      total t n = n*n+1 ∧ (∃ pool, Packed n pool t ∧ pool.length = 2*n) ∧
      ∀ u, (task n).Solution r u →
        n*n+1 ≤ total u n ∧ ∀ pool, Packed n pool u → 2*n ≤ pool.length := by
  obtain ⟨t,yes,ok,h⟩ := computes n r budget
  refine ⟨t,yes,ok,?_,?_,?_⟩
  · suffices ∀ i ≤ n, total t i = total (tuple n) i from
      (this n (Nat.le_refl _)).trans (unshared ok).2
    intro i le
    induction i with
    | zero => rw [total,total,h 0 le,at_out le]
    | succ i ih => rw [total,total,ih (by omega),h _ le,at_out le]
  · cases n with
    | zero => omega
    | succ n =>
      obtain ⟨pool,count,all⟩ := shared_attained n
      refine ⟨pool,?_,count⟩
      intro i le u m
      rw [h i le,← at_out le] at m
      exact all _ _ m
  · intro u valid
    refine ⟨(unshared valid).1,?_⟩
    cases n with
    | zero => omega
    | succ n => exact fun _ all => shared_min valid all

end InvarGenT.Lattice.Multi.Prefixes

import InvarGenT.Linear.Trace

namespace InvarGenT.Linear.Trace

theorem start_rows (rs : Rows) : (start rs).map Tagged.row = rs := by
  have h (xs : Rows) (k : Nat) : (xs.zipIdx k).map Prod.fst = xs := by
    induction xs generalizing k <;> simp_all [List.zipIdx_cons]
  rw [start,List.map_map]
  exact h _ _

theorem projected (x : Name) (ts : List Tagged) :
    (step x ts).map Tagged.row = project x (ts.map Tagged.row) := by
  simp only [step,project,List.map_append,List.map_flatMap,List.map_map,
    List.filter_map,List.flatMap_map]
  rfl

theorem found (ts : List Tagged) :
    (ts.find? (fun t => t.row.absurd)).isSome = (ts.map Tagged.row).any Row.absurd := by
  cases e : ts.find? (fun t => t.row.absurd) with
  | some t =>
    have h := List.find?_some e
    exact Eq.symm (List.any_eq_true.mpr ⟨t.row,
      List.mem_map.mpr ⟨_,List.mem_of_find?_eq_some e,rfl⟩,h⟩)
  | none =>
    rw [List.any_map]
    exact Eq.symm (List.any_eq_false.mpr (List.find?_eq_none.mp e))

theorem search_iff (m n : Nat) (ts : List Tagged) :
    (search m n ts).isSome = refute m n (ts.map Tagged.row) := by
  induction n generalizing ts with
  | zero => exact found ts
  | succ n ih =>
    rw [search,refute,← found,List.filter_map]
    cases e : ts.find? (fun t => t.row.absurd) with
    | some t => rfl
    | none =>
      simp only [Function.comp_def,Option.isSome_none]
      simp only [Bool.false_eq_true,if_false,List.length_map]
      generalize ts.filter _ = live
      split
      · rfl
      cases live with
      | nil => rfl
      | cons t ts =>
        obtain ⟨⟨c,ds⟩,cert⟩ := t
        cases ds with
        | nil => rfl
        | cons p ds =>
          obtain ⟨x,k⟩ := p
          exact (ih _).trans (congrArg (refute m n) (projected x (⟨⟨c,(x,k)::ds⟩,cert⟩::ts)))

theorem extract_iff (rs : Rows) (m n : Nat) :
    (extract rs m n).isSome = refute m n rs := by
  simp [extract,search_iff,start_rows]

/-- Every refutation by the direct solver has a replayable certificate.
    Its multipliers work uniformly for all valuations. -/
theorem certificate {rs : Rows} {m n : Nat} (h : refute m n rs) :
    ∃ c, extract rs m n = some c ∧ c.check rs ∧ ∀ ρ, c.total ρ rs < 0 := by
  rw [← extract_iff] at h
  obtain ⟨c,ec⟩ := Option.isSome_iff_exists.mp h
  exact ⟨c,ec,extract_check ec,Combination.negative (extract_check ec)⟩

end InvarGenT.Linear.Trace

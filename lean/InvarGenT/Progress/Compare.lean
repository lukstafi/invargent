import InvarGenT.Progress.Evidence

namespace InvarGenT.Progress.Machine
open Runtime Outcome

variable {V : Type} {M : Machine V} {s : Scope}
    {mode : Mode} {inv : Invariant} {ext : External}

theorem read_integer {v m} (h : HasAt mode inv ext M.heap v (.int m)) :
    M.read v = .value m := by rw [read,h.integer]

/-- Each operand that returns is an integer. A comparison that returns
    gives either the guard premise or an explicit reason to skip the arm. -/
theorem compare_reports (svc : M.Services mode inv ext)
    {Γ ρ l r x y C U} {run : Runner V}
    (env : Models (HasAt mode inv ext M.heap) ρ Γ)
    (left : Judgment inv mode false Γ l (.int x))
    (right : Judgment inv mode false Γ r (.int y))
    (hl : Reports (Eval M.heap M.calls ρ l) C U (run ρ l))
    (hr : Reports (Eval M.heap M.calls ρ r) C U (run ρ r)) :
    Reports (Attempt (fun _ => Failed M.heap M.calls ρ l r) (Passed M.heap M.calls ρ l r))
      C U (M.compare run ρ l r) := by
  unfold compare
  apply hl.bind
  intro u el
  apply hr.bind
  intro v er
  have hu := el.preserves svc.accurate svc.contract env left
  have hv := er.preserves svc.accurate svc.contract env right
  rw [read_integer hu,read_integer hv]
  change Attempt _ _ (if x ≤ y then none else some ())
  split
  · rename_i le
    exact ⟨u,v,x,y,el,er,hu.integer,hv.integer,le⟩
  · rename_i gt
    exact ⟨u,v,x,y,el,er,hu.integer,hv.integer,Int.lt_of_not_ge gt⟩

/-- A nonempty conjunction of comparisons may stop at the first false
    comparison. A successful arm has evidence for every comparison. -/
theorem guards_report (svc : M.Services mode inv ext) {Γ ρ m} {l r : Fin m → Expr}
    {x y : Fin m → Int} {C U} {run : Runner V}
    (env : Models (HasAt mode inv ext M.heap) ρ Γ)
    (left : ∀ i, Judgment inv mode false Γ (l i) (.int (x i)))
    (right : ∀ i, Judgment inv mode false Γ (r i) (.int (y i)))
    (hl : ∀ i, Reports (Eval M.heap M.calls ρ (l i)) C U (run ρ (l i)))
    (hr : ∀ i, Reports (Eval M.heap M.calls ρ (r i)) C U (run ρ (r i))) :
    Reports (Attempt (fun _ => ∃ i, Failed M.heap M.calls ρ (l i) (r i))
      (∀ i, Passed M.heap M.calls ρ (l i) (r i))) C U
      (Outcome.first fun i => M.compare run ρ (l i) (r i)) := by
  apply first_reports
  intro i
  apply (compare_reports svc env (left i) (right i) (hl i) (hr i)).map _ id id
  rintro (_|_) h
  · exact h
  · exact ⟨i,h⟩

/-- The body is typed only after all comparisons passed. -/
theorem guard_consequence (svc : M.Services mode inv ext)
    {Γ ρ m} {l r : Fin m → Expr} {x y : Fin m → Int}
    (env : Models (HasAt mode inv ext M.heap) ρ Γ)
    (left : ∀ i, Judgment inv mode false Γ (l i) (.int (x i)))
    (right : ∀ i, Judgment inv mode false Γ (r i) (.int (y i)))
    (passed : ∀ i, Passed M.heap M.calls ρ (l i) (r i)) : ∀ i, x i ≤ y i := by
  intro i
  obtain ⟨_,_,_,_,el,er,hl,hr,ok⟩ := passed i
  exact (comparison svc.accurate svc.contract env (left i) (right i) el er hl hr).mp ok

end InvarGenT.Progress.Machine

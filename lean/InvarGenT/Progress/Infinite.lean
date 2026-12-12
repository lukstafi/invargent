import InvarGenT.Progress.Stops

namespace InvarGenT.Progress.Machine
open Runtime Outcome

variable {V : Type} {M : Machine V} {s : Scope} {mode : Mode} {inv : Invariant} {ext : External}

/-- For a fixed expression only finitely many subcomputations must
    settle. A recursive call is counted as one subcomputation. -/
theorem stop_step (mem : M.Storage s) {ρ e}
    (known : s.admits e) (ready : ReadyAt mode inv ext M.heap ρ e)
    (children : M.Children ρ e) :
    Settled (fun _ => True) (fun d => M.step (M.run d) ρ e) := by
  cases e with
  | var | lit | abs => exact Settled.returned trivial
  | reject => exact Settled.fault _
  | add a b =>
    simp only [step]
    apply Settled.bind (children (.direct .addLeft))
    intro u _
    apply Settled.bind (children (.direct .addRight))
    intro v _
    unfold read
    cases M.heap u <;> cases M.heap v <;>
      first | exact Settled.returned trivial | exact Settled.fault _
  | scale k a =>
    simp only [step]
    apply Settled.bind (children (.direct .scale))
    intro u _
    unfold read
    cases M.heap u <;> first | exact Settled.returned trivial | exact Settled.fault _
  | ctor k args =>
    simp only [step]
    apply (Settled.collect _ (fun i => children (.direct (.field i)))).bind
    exact fun _ _ => Settled.returned trivial
  | app f a =>
    simp only [step]
    apply Settled.bind (children (.direct .fn))
    intro fn ef
    apply Settled.bind (children (.direct .arg))
    exact fun _ ea => stop_dispatch mem children ef ea
  | assertLe a b e =>
    simp only [step]
    apply Settled.bind (children (.direct .leLeft))
    intro u _
    apply Settled.bind (children (.direct .leRight))
    intro v _
    unfold read
    cases M.heap u <;> cases M.heap v <;> try exact Settled.fault _
    simp only [bind,thenRun]
    rename_i m n
    by_cases le : m ≤ n
    · simp only [if_pos le]
      exact Settled.map (children (.direct .leBody)) fun _ _ => trivial
    · simp only [if_neg le]
      exact Settled.fault _
  | assertEq a b e =>
    simp only [step]
    apply Settled.bind (children (.direct .eqLeft))
    intro _ _
    apply Settled.bind (children (.direct .eqRight))
    exact fun _ _ => Settled.map (children (.direct .eqBody)) fun _ _ => trivial
  | letIn p rhs e =>
    simp only [step]
    apply Settled.bind (children (.direct .rhs))
    intro v eval
    cases hit : M.probe p v with
    | none => exact Settled.unmatched
    | some vs =>
      have matched := (probe_iff mem known.1).mp hit
      exact Settled.map (children (.opening eval matched)) fun _ _ => trivial
  | letRec x σ rhs e =>
    obtain ⟨_,_,_,_,typed⟩ := ready
    cases typed with
    | letRec safe _ _ _ =>
      have built := mem.recursive ρ x rhs known.2.1 known.1 safe
      exact Settled.map (children (.recBody built)) fun _ _ => trivial

theorem next_running (mem : M.Storage s) (svc : M.Services mode inv ext)
    {ρ e} (known : s.admits e) (ready : ReadyAt mode inv ext M.heap ρ e)
    (forever : M.Running ρ e) :
    ∃ δ f, Visit M.heap M.calls ρ e δ f ∧ M.Running δ f := by
  apply Classical.byContradiction
  intro last
  have children : M.Children ρ e := by
    intro δ f go
    exact stopped mem svc (Scope.visit mem.closed known go)
      (go.ready svc.accurate svc.contract ready) (fun h => last ⟨δ,f,go,h⟩)
  obtain ⟨d,h⟩ := (stop_step mem known ready children).ends
  exact h (forever (d+1))

end InvarGenT.Progress.Machine

namespace InvarGenT.Progress.Machine
open Runtime

variable {V : Type} (M : Machine V)

/-- A single infinite execution path. Every expression selected on the
    path itself exhausts every finite budget in the ordered interpreter. -/
def Infinite (ρ : Store V) (e : Expr) :=
  ∃ states : Nat → Store V × Expr, states 0 = (ρ,e) ∧
    ∀ i, M.Running (states i).1 (states i).2 ∧
      Visit M.heap M.calls (states i).1 (states i).2 (states (i+1)).1 (states (i+1)).2

def Returns (ρ : Store V) (e : Expr) :=
  ∃ v, Eval M.heap M.calls ρ e v ∧ ∃ n, ∀ d ≥ n, M.run d ρ e = .value v

def Misses (ρ : Store V) (e : Expr) :=
  Exposed M.heap M.calls ρ e ∧ ∃ n, ∀ d ≥ n, M.run d ρ e = .unmatched

variable {M} {s : Scope} {mode : Mode} {inv : Invariant} {ext : External}

theorem Infinite.running {ρ e} (walk : M.Infinite ρ e) : M.Running ρ e := by
  obtain ⟨states,start,h⟩ := walk
  have atZero := (h 0).1
  rw [start] at atZero
  exact atZero

theorem infinite (mem : M.Storage s) (svc : M.Services mode inv ext)
    {ρ e} (known : s.admits e) (ready : ReadyAt mode inv ext M.heap ρ e)
    (forever : M.Running ρ e) : M.Infinite ρ e := by
  let Point := {p : Store V × Expr //
    s.admits p.2 ∧ ReadyAt mode inv ext M.heap p.1 p.2 ∧ M.Running p.1 p.2}
  have step (p : Point) : ∃ q : Point, Visit M.heap M.calls p.val.1 p.val.2 q.val.1 q.val.2 := by
    obtain ⟨δ,f,go,runs⟩ := next_running mem svc p.property.1 p.property.2.1 p.property.2.2
    exact ⟨⟨(δ,f),Scope.visit mem.closed p.property.1 go,
      go.ready svc.accurate svc.contract p.property.2.1,runs⟩,go⟩
  let path : Nat → Point := Nat.rec ⟨(ρ,e),known,ready,forever⟩ fun _ p => (step p).choose
  exact ⟨fun i => (path i).val,rfl,fun i =>
    ⟨(path i).property.2.2,(step (path i)).choose_spec⟩⟩

/-- A fuel-free classification for the deterministic evaluator. The
    positive evidence is expressed in the original relational semantics. -/
theorem behavior (mem : M.Storage s) (svc : M.Services mode inv ext)
    {ρ e} (known : s.admits e) (ready : ReadyAt mode inv ext M.heap ρ e) :
    M.Returns ρ e ∨ M.Misses ρ e ∨ M.Infinite ρ e := by
  by_cases forever : M.Running ρ e
  · exact .inr (.inr (infinite mem svc known ready forever))
  obtain ⟨n,done⟩ := Classical.not_forall.mp forever
  have stable := fun d le => M.stable (m := d) le done
  have report := run_sound mem svc n known ready
  cases eq : M.run n ρ e <;> rw [eq] at report stable
  · exact .inl ⟨_,report,n,stable⟩
  · exact (done eq).elim
  · exact .inr (.inl ⟨report,n,stable⟩)
  · exact False.elim report

theorem dichotomy (mem : M.Storage s) (svc : M.Services mode inv ext)
    {ρ e} (known : s.admits e) (ready : ReadyAt mode inv ext M.heap ρ e)
    (complete : Exhaustive M.heap M.calls ρ e) : M.Returns ρ e ∨ M.Infinite ρ e := by
  rcases behavior mem svc known ready with h | miss | path
  · exact .inl h
  · exact (complete.excludes miss.1).elim
  · exact .inr path

end InvarGenT.Progress.Machine

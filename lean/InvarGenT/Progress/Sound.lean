import InvarGenT.Progress.Apply
import InvarGenT.Progress.Fuel

namespace InvarGenT.Progress.Machine
open Runtime Outcome

variable {V : Type} {M : Machine V} {s : Scope} {mode : Mode} {inv : Invariant} {ext : External}
    {run : Runner V} {d : Nat}

theorem Sound.child (sound : M.Sound s mode inv ext d run)
    (mem : M.Storage s) (svc : M.Services mode inv ext)
    {ρ e δ f} (known : s.admits e) (ready : ReadyAt mode inv ext M.heap ρ e)
    (go : Visit M.heap M.calls ρ e δ f) :
    Reports (Eval M.heap M.calls δ f) (Depth M.heap M.calls (d+1) ρ e)
      (Exposed M.heap M.calls ρ e) (run δ f) :=
  Correct.descend go (sound (Scope.visit mem.closed known go)
    (go.ready svc.accurate svc.contract ready))

theorem let_reports (mem : M.Storage s) (svc : M.Services mode inv ext)
    (sound : M.Sound s mode inv ext d run)
    {ρ p rhs e} (known : s.admits (.letIn p rhs e))
    (ready : ReadyAt mode inv ext M.heap ρ (.letIn p rhs e)) :
    Correct M.heap M.calls (d+1) ρ (.letIn p rhs e) (M.step run ρ (.letIn p rhs e)) := by
  rw [step]
  apply (sound.child mem svc known ready (.direct .rhs)).bind
  intro v eval
  cases probed : M.probe p v with
  | none => exact Exposed.here (.opening eval ((misses mem known.1).mp probed))
  | some vs =>
    have matched := (probe_iff mem known.1).mp probed
    exact (sound.child mem svc known ready (.opening eval matched)).map
      (fun _ => Eval.letIn eval matched) id id

theorem step_sound (mem : M.Storage s) (svc : M.Services mode inv ext)
    (sound : M.Sound s mode inv ext d run) :
    M.Sound s mode inv ext (d+1) (M.step run) := by
  intro ρ e known ready
  have sub := fun {δ f} (go : Visit M.heap M.calls ρ e δ f) =>
    sound.child mem svc known ready go
  cases e with
  | var x => exact Eval.var x
  | lit n => exact Eval.lit (mem.integer n)
  | reject =>
    obtain ⟨_,_,_,_,typed⟩ := ready
    cases typed
  | abs p m l r e => exact Eval.closure (mem.closure _ _ known.1)
  | ctor k args =>
    rw [step]
    apply (collect_reports _ _ (fun i => sub (.direct (.field i)))).bind
    intro fields h
    exact Eval.block h (mem.block _ _ known.1)
  | add a b =>
    rw [step]
    apply (sub (.direct .addLeft)).bind
    intro u el
    apply (sub (.direct .addRight)).bind
    intro v er
    obtain ⟨_,_,_,env,typed⟩ := ready
    cases typed with
    | add l r =>
      have hu := el.preserves svc.accurate svc.contract env l
      have hv := er.preserves svc.accurate svc.contract env r
      rw [read_integer hu,read_integer hv]
      exact Eval.add el er hu.integer hv.integer (mem.integer _)
  | scale k a =>
    rw [step]
    apply (sub (.direct .scale)).bind
    intro u el
    obtain ⟨_,_,_,env,typed⟩ := ready
    cases typed with
    | scale _ l =>
      have hu := el.preserves svc.accurate svc.contract env l
      rw [read_integer hu]
      exact Eval.scale el hu.integer (mem.integer _)
  | app f a =>
    rw [step]
    apply (sub (.direct .fn)).bind
    intro fn ef
    apply (sub (.direct .arg)).bind
    intro arg ea
    obtain ⟨_,_,_,env,typed⟩ := ready
    cases typed with
    | app hf ha =>
      exact dispatch_reports mem svc sound ef ea
        (ef.preserves svc.accurate svc.contract env hf)
        (ea.preserves svc.accurate svc.contract env ha)
  | assertLe a b e =>
    rw [step]
    apply (sub (.direct .leLeft)).bind
    intro u el
    apply (sub (.direct .leRight)).bind
    intro v er
    obtain ⟨_,_,_,env,typed⟩ := ready
    cases typed with
    | assertLe l r le _ =>
      have hu := el.preserves svc.accurate svc.contract env l
      have hv := er.preserves svc.accurate svc.contract env r
      rw [read_integer hu,read_integer hv]
      simp only [bind,thenRun,if_pos le]
      exact (sub (.direct .leBody)).map (fun _ => Eval.assertLe el er hu.integer hv.integer le) id id
  | assertEq a b e =>
    rw [step]
    apply (sub (.direct .eqLeft)).bind
    intro u el
    apply (sub (.direct .eqRight)).bind
    intro v er
    exact (sub (.direct .eqBody)).map (fun _ => Eval.assertEq el er) id id
  | letIn => exact let_reports mem svc sound known ready
  | letRec x σ rhs e =>
    obtain ⟨_,_,_,_,typed⟩ := ready
    cases typed with
    | letRec safe _ _ _ =>
      have built := mem.recursive ρ x rhs known.2.1 known.1 safe
      exact (sub (.recBody built)).map (fun _ => Eval.letRec built) id id

theorem run_sound (mem : M.Storage s) (svc : M.Services mode inv ext) (d : Nat) :
    M.Sound s mode inv ext d (M.run d) := by
  induction d with
  | zero => exact fun _ _ => Depth.zero
  | succ n ih => exact step_sound mem svc ih

end InvarGenT.Progress.Machine

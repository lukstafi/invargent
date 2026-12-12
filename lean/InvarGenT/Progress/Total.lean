import InvarGenT.Progress.Coverage

namespace InvarGenT.Progress.Coverage
open Runtime Outcome
variable {V : Type} {P : Coverage} {mode : Mode} {inv : Invariant} {ext : External}
    {heap : Heap V} {calls : Calls V}

theorem branch_fit {recv c Γ p m} {l r : Fin m → Expr} {body t u}
    (arm : Branch inv mode recv c Γ p l r body t u) : body = .reject ∨ p.Fits t := by
  cases arm with
  | arm fit _ => exact fit

theorem no_gap (valid : P.Valid (HasAt mode inv ext heap) heap)
    (acc : AccurateAt mode inv ext heap) (contract : ContractAt mode inv ext heap calls)
    {ρ e} (ready : ReadyAt mode inv ext heap ρ e) (total : P.total e) : ¬ Gap heap calls ρ e := by
  obtain ⟨Γ,c,t,env,typed⟩ := ready
  intro bad
  cases bad with
  | opening ev miss =>
    cases typed with
    | letIn h arm =>
      obtain ⟨_,cover⟩ := total.1 _ (branch_fit arm)
      obtain ⟨_,hit⟩ := Matrix.covered_let cover valid.registered valid.inhabited
        (ev.preserves acc contract env h)
      exact miss _ hit
    | shared first types checks fit _ _ =>
      obtain ⟨_,cover⟩ := total.1 _ (.inr (fit first))
      obtain ⟨_,hit⟩ := Matrix.covered_let cover valid.registered valid.inhabited
        (ev.preserves acc contract env (checks first))
      exact miss _ hit
  | @application f a fn arg saved _ p m l r e ef ea eq blocked =>
    cases typed with
    | app hf ha =>
      have argTy := ea.preserves acc contract env ha
      have frame := (ef.preserves acc contract env hf).observe
      rw [eq] at frame
      cases frame with
      | closure _ abs =>
        cases abs with
        | abs arms =>
          obtain ⟨_,cover⟩ := (valid.closures _ _ _ eq).1 _ (fun i => branch_fit (arms i))
            (Matrix.integer ⟨p,m,l,r⟩ (e := e) arms acc argTy)
          exact cover.enabled valid.registered valid.inhabited argTy saved blocked

theorem exhaustive (valid : P.Valid (HasAt mode inv ext heap) heap)
    (acc : AccurateAt mode inv ext heap) (contract : ContractAt mode inv ext heap calls)
    {ρ e} (ready : ReadyAt mode inv ext heap ρ e) (total : P.total e) :
    Exhaustive heap calls ρ e :=
  fun _ _ path => no_gap valid acc contract (path.ready acc contract ready)
    (P.reaches valid total path)

theorem no_uncovered (valid : P.Valid (Has inv ext heap) heap)
    (acc : Accurate inv ext heap) (contract : Contract inv ext heap calls)
    {ρ Γ foreign items} (env : Models (Has inv ext heap) ρ Γ)
    (ok : WellTyped inv Γ items) (total : P.program items)
    (supplied : ∀ i ∈ items, Supplies inv ext heap foreign i) :
    ¬ Uncovered heap calls foreign ρ items := by
  intro miss
  induction miss generalizing Γ with
  | «export» ev impossible =>
    obtain ⟨_,_,h,cover⟩ := (total _ (.head _)).2
    cases ok with
    | cons initial _ =>
      cases initial with
      | define _ _ _ typed _ =>
        obtain ⟨_,hit⟩ := Matrix.covered_let cover valid.registered valid.inhabited
          (ev.preserves acc contract env (typed _ h))
        exact impossible _ hit
  | inside atItem failed =>
    have ready := atItem.ready acc contract supplied ok env
    exact (exhaustive valid acc contract ready (focus total atItem)).excludes failed
  | later step _ ih =>
    cases ok with
    | cons initial tail =>
      exact ih (step.models acc contract (supplied _ (.head _)) initial env) tail
        (fun i m => total i (.tail _ m)) (fun i m => supplied i (.tail _ m))

end InvarGenT.Progress.Coverage

namespace InvarGenT.Progress.Machine
open Runtime Outcome

variable {V : Type} (M : Machine V)

def LoadProgress (foreign : Name → V) (inv : Invariant) (ext : External)
    (Γ : Env) (ρ : Store V) (items : List Item) (d : Nat) :=
  (∃ δ, M.load foreign d ρ items = .value δ ∧ Final M foreign inv ext Γ ρ items δ) ∨
    (M.load foreign d ρ items = .cutoff ∧ Pending M.heap M.calls foreign d ρ items)

variable {M} {P : Coverage} {s : Scope} {inv : Invariant} {ext : External} {foreign : Name → V}

theorem load_total (mem : M.Storage s) (svc : M.Services .single inv ext)
    (valid : P.Valid (Has inv ext M.heap) M.heap)
    {ρ Γ items} (known : s.program items) (ok : WellTyped inv Γ items)
    (supplied : ∀ i ∈ items, Supplies inv ext M.heap foreign i)
    (env : Models (Has inv ext M.heap) ρ Γ)
    (total : P.program items) (d : Nat) : M.LoadProgress foreign inv ext Γ ρ items d := by
  have report := load_reports mem svc known ok supplied env d
  unfold LoadProgress
  cases h : M.load foreign d ρ items with
  | value δ => rw [h] at report; exact .inl ⟨δ,rfl,report⟩
  | cutoff => rw [h] at report; exact .inr ⟨rfl,report⟩
  | unmatched =>
    rw [h] at report
    exact (Coverage.no_uncovered valid svc.accurate svc.contract env ok total supplied report).elim
  | fault => rw [h] at report; exact False.elim report

end InvarGenT.Progress.Machine

import InvarGenT.Progress.Sound

namespace InvarGenT.Progress
open Runtime Formula

variable {V : Type} {heap : Heap V} {calls : Calls V}

def Exhaustive (heap : Heap V) (calls : Calls V) (ρ : Store V) (e : Expr) :=
  ∀ δ f, Reaches heap calls ρ e δ f → ¬ Gap heap calls δ f

theorem Exhaustive.excludes {ρ e} (all : Exhaustive heap calls ρ e) :
    ¬ Exposed heap calls ρ e := fun ⟨δ,f,path,miss⟩ => all δ f path miss

def Advances (heap : Heap V) (calls : Calls V) (n : Nat) (ρ : Store V) (e : Expr)
    (result : Outcome V) :=
  (∃ v, result = .value v ∧ Eval heap calls ρ e v) ∨
    (result = .cutoff ∧ Depth heap calls n ρ e)

theorem Correct.advances {n ρ e result} (ok : Correct heap calls n ρ e result)
    (coverage : Exhaustive heap calls ρ e) : Advances heap calls n ρ e result := by
  cases result with
  | value v => exact .inl ⟨v,rfl,ok⟩
  | cutoff => exact .inr ⟨rfl,ok⟩
  | fault => exact False.elim ok
  | unmatched => exact (coverage.excludes ok).elim

theorem Correct.spec {n ρ e result} (ok : Correct heap calls n ρ e result) :
    Advances heap calls n ρ e result ∨ (result = .unmatched ∧ Exposed heap calls ρ e) := by
  cases result with
  | value v => exact .inl (.inl ⟨v,rfl,ok⟩)
  | cutoff => exact .inl (.inr ⟨rfl,ok⟩)
  | fault => exact False.elim ok
  | unmatched => exact .inr ⟨rfl,ok⟩

namespace Machine
variable {M : Machine V} {s : Scope} {mode : Mode} {inv : Invariant} {ext : External}

theorem returned (mem : M.Storage s) (svc : M.Services mode inv ext)
    {ρ Γ c e t d v} (known : s.admits e) (env : Models (HasAt mode inv ext M.heap) ρ Γ)
    (typed : Judgment inv mode c Γ e t) (result : M.run d ρ e = .value v) :
    Eval M.heap M.calls ρ e v ∧ HasAt mode inv ext M.heap v t := by
  have ok := run_sound mem svc d known ⟨_,_,_,env,typed⟩
  rw [result] at ok
  have eval : Eval M.heap M.calls ρ e v := ok
  exact ⟨eval,eval.preserves svc.accurate svc.contract env typed⟩

theorem progress (mem : M.Storage s) (svc : M.Services mode inv ext)
    {ρ e} (known : s.admits e) (ready : ReadyAt mode inv ext M.heap ρ e)
    (coverage : Exhaustive M.heap M.calls ρ e) (d : Nat) :
    Advances M.heap M.calls d ρ e (M.run d ρ e) :=
  (run_sound mem svc d known ready).advances coverage

theorem complete (mem : M.Storage s) (svc : M.Services mode inv ext)
    {ρ e} (known : s.admits e) (ready : ReadyAt mode inv ext M.heap ρ e)
    (coverage : Exhaustive M.heap M.calls ρ e)
    {d : Nat} (bounded : ¬ Depth M.heap M.calls d ρ e) :
    ∃ v, Eval M.heap M.calls ρ e v ∧ ∀ k ≥ d, M.run k ρ e = .value v := by
  obtain ⟨v,done,eval⟩ | ⟨_,high⟩ := progress mem svc known ready coverage d
  · exact ⟨v,eval,fun _ le => (M.stable le (by rw [done]; nofun)).trans done⟩
  · exact (bounded high).elim

/-- Every finite installation prefix and every subsequent visit are
    covered. Match exhaustiveness is separate from type checking. -/
theorem checked_progress {check : Prop → Formula → Prop} (trust : Reliable check)
    {facts : Nat → Invariant} {r : Nat} (mem : M.Storage s)
    (rounds : Rounds (Rule s.ctor) facts) (prims : Contract (facts r) ext M.heap M.calls)
    (available : ∀ x u a b, ext x a b → Has (facts r) ext M.heap u a → ∃ v, M.calls x u v)
    {foreign ρ program δ e η f Γ}
    (supplied : ∀ i ∈ program, Supplies (facts r) ext M.heap foreign i)
    (env : Models (Has (facts r) ext M.heap) ρ Γ)
    (ok : Checked check (facts r) Γ program)
    (known : s.program program)
    (focus : Focus M.heap M.calls foreign ρ program δ e)
    (path : Reaches M.heap M.calls δ e η f) (d : Nat) :
    Correct M.heap M.calls d η f (M.run d η f) := by
  have accurate : Accurate (facts r) ext M.heap := accurate_round mem.known rounds r
  have ready := focus.ready accurate prims supplied (checked_programs_are_typable trust ok) env
  exact run_sound mem (mode := .single) ⟨accurate,prims,available⟩ d
    (Scope.reaches mem.closed (Scope.focus known focus) path) (path.ready accurate prims ready)

end Machine
end InvarGenT.Progress

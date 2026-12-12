import InvarGenT.Progress.Compare

namespace InvarGenT.Progress
open Runtime Outcome

variable {V : Type}

theorem apply_of_passed {heap : Heap V} {calls : Calls V}
    {ρ f a fn arg saved n} {p : Fin n → Pat} {m : Fin n → Nat}
    {l r : (i : Fin n) → Fin (m i) → Expr} {e : Fin n → Expr}
    (i : Fin n) {vs v} (ef : Eval heap calls ρ f fn) (ea : Eval heap calls ρ a arg)
    (eq : heap fn = .closure saved (.abs p m l r e))
    (matched : Matches heap (p i) arg vs)
    (passed : ∀ j, Passed heap calls (saved.extend vs) (l i j) (r i j))
    (body : Eval heap calls (saved.extend vs) (e i) v) : Eval heap calls ρ (.app f a) v := by
  unfold Passed at passed
  obtain ⟨u,h⟩ := Classical.skolem.mp passed
  obtain ⟨w,h⟩ := Classical.skolem.mp h
  obtain ⟨x,h⟩ := Classical.skolem.mp h
  obtain ⟨y,h⟩ := Classical.skolem.mp h
  exact .apply i ef ea eq matched (fun j => (h j).1) (fun j => (h j).2.1)
    (fun j => (h j).2.2) body

namespace Machine
variable {M : Machine V} {s : Scope} {mode : Mode} {inv : Invariant} {ext : External}
    {run : Runner V} {d : Nat}

theorem attempt_reports (mem : M.Storage s) (svc : M.Services mode inv ext)
    (sound : M.Sound s mode inv ext d run)
    {ρ f a fn arg saved n} {p : Fin n → Pat} {m : Fin n → Nat}
    {l r : (i : Fin n) → Fin (m i) → Expr} {e : Fin n → Expr} {u t}
    (ef : Eval M.heap M.calls ρ f fn) (ea : Eval M.heap M.calls ρ a arg)
    (func : HasAt mode inv ext M.heap fn (.arr u t))
    (value : HasAt mode inv ext M.heap arg u)
    (eq : M.heap fn = .closure saved (.abs p m l r e)) (i : Fin n) :
    Reports (Attempt (Eval M.heap M.calls ρ (.app f a))
        (Blocked M.heap M.calls saved arg (p i) (l i) (r i)))
      (Depth M.heap M.calls (d+1) ρ (.app f a))
      (Exposed M.heap M.calls ρ (.app f a))
      (M.attempt run saved arg (p i) (l i) (r i) (e i)) := by
  obtain ⟨pat,ls,rs,es⟩ := (mem.closed _ _ _ eq).2 i
  unfold attempt
  cases probed : M.probe (p i) arg with
  | none => exact fun vs hit => ((misses mem pat).mp probed vs hit).elim
  | some vs =>
    have hit := (probe_iff mem pat).mp probed
    obtain ⟨_,_,inner,guards⟩ := func.enter value svc.accurate eq hit
    cases guards with
    | guards x y left right go =>
      have checks := guards_report (run := run) svc inner left right
        (fun j => Correct.descend (.arm i ef ea eq hit (.inl ⟨j,.inl rfl⟩))
          (sound (ls j) ⟨_,_,_,inner,left j⟩))
        (fun j => Correct.descend (.arm i ef ea eq hit (.inl ⟨j,.inr rfl⟩))
          (sound (rs j) ⟨_,_,_,inner,right j⟩))
      apply checks.bind
      rintro (_|_) ok
      · have body := go (guard_consequence svc inner left right ok)
        have step := Correct.descend (.arm i ef ea eq hit (.inr ⟨rfl,ok⟩))
          (sound es ⟨_,_,_,inner,body⟩)
        apply step.bind
        exact fun _ ev => apply_of_passed i ef ea eq hit ok ev
      · change Blocked _ _ _ _ _ _ _
        intro ws matched
        have same := Option.some.inj (probed.symm.trans ((probe_iff mem pat).mpr matched))
        subst ws
        exact ok

end Machine
end InvarGenT.Progress

namespace InvarGenT.Progress
open Runtime Outcome
variable {V : Type} {mode : Mode} {inv : Invariant} {ext : External}

inductive Callable : Node V → Prop where
  | primitive (x) : Callable (.primitive x)
  | closure (saved) {n : Nat} (p : Fin n → Pat) (m : Fin n → Nat)
      (l r : (i : Fin n) → Fin (m i) → Expr) (e : Fin n → Expr) :
      Callable (.closure saved (.abs p m l r e))

theorem callable {heap : Heap V} {fn u t} (func : HasAt mode inv ext heap fn (.arr u t)) :
    Callable (heap fn) := by
  have frame := func.observe
  generalize heap fn = node at *
  generalize ht : Ty.arr u t = a at frame
  cases frame with
  | primitive => exact .primitive _
  | closure => exact .closure ..
  | @block k _ a _ _ _ =>
    obtain ⟨_,_,_,bad⟩ := k.datatype a
    rw [bad] at ht
    contradiction
  | _ => contradiction

namespace Machine
variable {M : Machine V} {s : Scope} {run : Runner V} {d : Nat}

theorem dispatch_reports (mem : M.Storage s) (svc : M.Services mode inv ext)
    (sound : M.Sound s mode inv ext d run)
    {ρ f a fn arg u t}
    (ef : Eval M.heap M.calls ρ f fn) (ea : Eval M.heap M.calls ρ a arg)
    (func : HasAt mode inv ext M.heap fn (.arr u t))
    (value : HasAt mode inv ext M.heap arg u) :
    Correct M.heap M.calls (d+1) ρ (.app f a) (M.dispatch run fn arg) := by
  have shape := callable func
  unfold dispatch
  generalize eq : M.heap fn = node at shape ⊢
  cases shape with
  | primitive x =>
    obtain ⟨v,ok⟩ := svc.available _ _ _ _ (func.primitive eq) value
    change M.call x arg = some v at ok
    simp only [ok]
    exact Eval.call ef ea eq ok
  | closure saved p m l r e =>
    have all := first_reports _ _ (attempt_reports mem svc sound ef ea func value eq)
    apply all.bind
    rintro (_|_) ok
    · exact Exposed.here (.application ef ea eq ok)
    · exact ok

end Machine
end InvarGenT.Progress

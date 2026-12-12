import InvarGenT.Progress.Settled
import InvarGenT.Progress.Checked

namespace InvarGenT.Progress.Machine
open Runtime Outcome

variable {V : Type} (M : Machine V)

def Running (ρ : Store V) (e : Expr) := ∀ d, M.run d ρ e = .cutoff

def Stops (ρ : Store V) (e : Expr) :=
  Settled (Eval M.heap M.calls ρ e) (fun d => M.run d ρ e)

def Children (ρ : Store V) (e : Expr) :=
  ∀ {δ f}, Visit M.heap M.calls ρ e δ f → M.Stops δ f

variable {M} {s : Scope} {mode : Mode} {inv : Invariant} {ext : External}

theorem stopped (mem : M.Storage s) (svc : M.Services mode inv ext)
    {ρ e} (known : s.admits e) (ready : ReadyAt mode inv ext M.heap ρ e)
    (done : ¬ M.Running ρ e) : M.Stops ρ e := by
  obtain ⟨n,h⟩ := Classical.not_forall.mp done
  refine ⟨n,M.run n ρ e,?_,fun _ le => M.stable le h⟩
  have ok := run_sound mem svc n known ready
  cases eq : M.run n ρ e with
  | value => rw [eq] at ok; exact ok
  | cutoff => exact (h eq).elim
  | _ => trivial

theorem stop_compare {ρ l r} (left : M.Stops ρ l) (right : M.Stops ρ r) :
    Settled (Attempt (fun _ => True) (Passed M.heap M.calls ρ l r))
      (fun d => M.compare (M.run d) ρ l r) := by
  unfold compare
  apply Settled.bind left
  intro u el
  apply Settled.bind right
  intro v er
  unfold read
  cases hu : M.heap u with
  | integer x =>
    cases hv : M.heap v with
    | integer y =>
      apply Settled.returned
      by_cases le : x ≤ y
      · rw [if_pos le]; exact ⟨_,_,_,_,el,er,hu,hv,le⟩
      · rw [if_neg le]; trivial
    | _ => exact Settled.fault _
  | _ => exact Settled.fault _

theorem stop_attempt (mem : M.Storage s)
    {ρ f a fn arg saved n} {p : Fin n → Pat} {m : Fin n → Nat}
    {l r : (i : Fin n) → Fin (m i) → Expr} {e : Fin n → Expr}
    (children : M.Children ρ (.app f a)) (ef : Eval M.heap M.calls ρ f fn)
    (ea : Eval M.heap M.calls ρ a arg) (eq : M.heap fn = .closure saved (.abs p m l r e))
    (i : Fin n) : Settled (Attempt (fun _ => True) True)
      (fun d => M.attempt (M.run d) saved arg (p i) (l i) (r i) (e i)) := by
  unfold attempt
  cases probed : M.probe (p i) arg with
  | none => exact Settled.returned trivial
  | some vs =>
    have pat := ((mem.closed _ _ _ eq).2 i).1
    have hit := (probe_iff mem pat).mp probed
    have each (j) := stop_compare (children (.arm i ef ea eq hit (.inl ⟨j,.inl rfl⟩)))
      (children (.arm i ef ea eq hit (.inl ⟨j,.inr rfl⟩)))
    apply (Settled.first _ each).bind
    rintro (_|⟨⟩) ok
    · apply Settled.bind (children (.arm i ef ea eq hit (.inr ⟨rfl,ok⟩)))
      exact fun _ _ => Settled.returned trivial
    · exact Settled.returned trivial

theorem stop_dispatch (mem : M.Storage s) {ρ f a fn arg}
    (children : M.Children ρ (.app f a)) (ef : Eval M.heap M.calls ρ f fn)
    (ea : Eval M.heap M.calls ρ a arg) :
    Settled (fun _ => True) (fun d => M.dispatch (M.run d) fn arg) := by
  unfold dispatch
  cases eq : M.heap fn with
  | primitive x =>
    dsimp only
    cases M.call x arg with
    | none => exact Settled.fault _
    | some => exact Settled.returned trivial
  | closure saved e =>
    cases e with
    | abs p m l r e =>
      apply (Settled.first _ (stop_attempt mem children ef ea eq)).bind
      rintro (_|_) _
      · exact Settled.unmatched
      · exact Settled.returned trivial
    | _ => exact Settled.fault _
  | _ => exact Settled.fault _

end InvarGenT.Progress.Machine

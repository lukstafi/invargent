import InvarGenT.Progress.Run

namespace InvarGenT.Progress.Machine
open Runtime Outcome

variable {V : Type} (M : Machine V) {small large : Runner V}
    (refine : ∀ ρ e, Refines (small ρ e) (large ρ e))
include refine

theorem compare_refines (ρ : Store V) (l r : Expr) :
    Refines (M.compare small ρ l r) (M.compare large ρ l r) := by
  unfold compare
  exact (refine ρ l).bind fun _ => (refine ρ r).bind fun _ => .inr rfl

theorem attempt_refines (saved : Store V) (arg : V)
    (p : Pat) {m : Nat} (l r : Fin m → Expr) (e : Expr) :
    Refines (M.attempt small saved arg p l r e) (M.attempt large saved arg p l r e) := by
  unfold attempt
  cases M.probe p arg with
  | none => exact .inr rfl
  | some vs =>
    apply Refines.bind (first_refines fun i => M.compare_refines refine _ (l i) (r i))
    rintro (_|_)
    · exact (refine _ e).bind fun _ => .inr rfl
    · exact .inr rfl

theorem dispatch_refines (fn arg : V) :
    Refines (M.dispatch small fn arg) (M.dispatch large fn arg) := by
  unfold dispatch
  cases M.heap fn with
  | closure saved e =>
    cases e with
    | abs p _ l r b =>
      apply Refines.bind (first_refines fun i =>
        M.attempt_refines refine saved arg (p i) (l i) (r i) (b i))
      exact fun _ => .inr rfl
    | _ => exact .inr rfl
  | _ => exact .inr rfl

theorem step_refines (ρ e) :
    Refines (M.step small ρ e) (M.step large ρ e) := by
  cases e with
  | add a b => exact (refine ρ a).bind fun _ => (refine ρ b).bind fun _ => .inr rfl
  | scale _ a => exact (refine ρ a).bind fun _ => .inr rfl
  | ctor _ args => exact (collect_refines fun i => refine ρ (args i)).bind fun _ => .inr rfl
  | app f a => exact (refine ρ f).bind fun _ => (refine ρ a).bind fun _ => M.dispatch_refines refine _ _
  | assertLe a b e =>
    rw [step,step]
    apply (refine ρ a).bind
    intro u
    apply (refine ρ b).bind
    intro v
    apply (Refines.refl (M.read u)).bind
    intro x
    apply (Refines.refl (M.read v)).bind
    intro y
    split
    · exact refine ρ e
    · exact .inr rfl
  | assertEq a b e => exact (refine ρ a).bind fun _ => (refine ρ b).bind fun _ => refine ρ e
  | letIn p rhs e =>
    rw [step,step]
    apply (refine ρ rhs).bind
    intro v
    cases M.probe p v with
    | none => exact .inr rfl
    | some vs => exact refine _ _
  | letRec => exact refine _ _
  | _ => exact .inr rfl

omit refine

theorem run_refines {n m : Nat} (le : n ≤ m) : ∀ ρ e, Refines (M.run n ρ e) (M.run m ρ e) := by
  induction n generalizing m with
  | zero => exact fun _ _ => .inl rfl
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m => exact M.step_refines (ih (Nat.le_of_succ_le_succ le))

theorem stable {n m : Nat} (le : n ≤ m) {ρ e} (done : M.run n ρ e ≠ .cutoff) :
    M.run m ρ e = M.run n ρ e := ((M.run_refines le ρ e).resolve_left done).symm

end InvarGenT.Progress.Machine

import InvarGenT.Progress.Outcome

namespace InvarGenT.Progress
open Outcome

variable {α β : Type}

/-- Increasing the fuel eventually gives one terminal outcome.
    P describes returned values. Faults will be ruled out separately. -/
def Terminal (P : α → Prop) : Outcome α → Prop
  | .value v => P v
  | .cutoff => False
  | _ => True

def Settled (P : α → Prop) (x : Nat → Outcome α) :=
  ∃ n r, Terminal P r ∧ ∀ d ≥ n, x d = r

namespace Settled
variable {P : α → Prop} {Q : β → Prop} {x : Nat → Outcome α}

theorem returned {a} (good : P a) : Settled P (fun _ => .value a) :=
  ⟨0,.value a,good,fun _ _ => rfl⟩

theorem fault (failure : Fault) : Settled P (fun _ => .fault failure) :=
  ⟨0,.fault failure,trivial,fun _ _ => rfl⟩

theorem unmatched : Settled P (fun _ => .unmatched) := ⟨0,.unmatched,trivial,fun _ _ => rfl⟩

theorem ends (h : Settled P x) : ∃ d, x d ≠ .cutoff := by
  obtain ⟨n,r,ok,fixed⟩ := h
  refine ⟨n,fun eq => ?_⟩
  rw [fixed n (Nat.le_refl _)] at eq
  subst r
  exact ok

theorem map {P' : α → Prop} (h : Settled P x) (f : ∀ a, P a → P' a) : Settled P' x := by
  obtain ⟨n,r,ok,fixed⟩ := h
  refine ⟨n,r,?_,fixed⟩
  cases r with
  | value a => exact f a ok
  | _ => exact ok

theorem bind {g : Nat → α → Outcome β} (h : Settled P x)
    (next : ∀ a, P a → Settled Q (fun d => g d a)) :
    Settled Q (fun d => x d >>= g d) := by
  obtain ⟨n,r,ok,fixed⟩ := h
  cases r with
  | value a =>
    obtain ⟨m,b,hb,after⟩ := next a ok
    refine ⟨max n m,b,hb,fun d le => ?_⟩
    simp only [fixed d (Nat.le_trans (Nat.le_max_left ..) le)]
    exact after d (Nat.le_trans (Nat.le_max_right ..) le)
  | cutoff => exact False.elim ok
  | fault err => exact ⟨n,.fault err,trivial,fun d le => by simp only [fixed d le]; rfl⟩
  | unmatched => exact ⟨n,.unmatched,trivial,fun d le => by simp only [fixed d le]; rfl⟩

theorem collect {n} (xs : Nat → Fin n → Outcome α) {p : Fin n → α → Prop}
    (h : ∀ i, Settled (p i) (fun d => xs d i)) :
    Settled (fun _ => True) (fun d => Outcome.collect (xs d)) := by
  induction n with
  | zero => exact returned trivial
  | succ n ih =>
    simp only [Outcome.collect]
    apply (h 0).bind
    intro _ _
    apply (ih (fun d i => xs d i.succ) (p := fun i => p i.succ) (fun i => h i.succ)).bind
    exact fun _ _ => returned trivial

theorem first {n} (xs : Nat → Fin n → Outcome (Option α)) {skip : Fin n → Prop}
    (h : ∀ i, Settled (Attempt P (skip i)) (fun d => xs d i)) :
    Settled (Attempt P (∀ i, skip i)) (fun d => Outcome.first (xs d)) := by
  induction n with
  | zero => exact returned (fun i => Fin.elim0 i)
  | succ n ih =>
    simp only [Outcome.first]
    apply (h 0).bind
    rintro (_|a) ok
    · apply (ih (fun d i => xs d i.succ) (skip := fun i => skip i.succ) (fun i => h i.succ)).map
      rintro (_|b) tail
      · exact Fin.cases ok tail
      · exact tail
    · exact returned ok

end Settled
end InvarGenT.Progress

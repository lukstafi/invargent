import Std

namespace InvarGenT.Progress

inductive Fault where
  | reject
  | assertion
  | shape
  | primitive
  deriving DecidableEq, Repr

/-- A missing arm and a fuel cutoff carry different evidence in the proof. -/
inductive Outcome (α : Type) where
  | value (a : α)
  | cutoff
  | unmatched
  | fault (reason : Fault)
  deriving DecidableEq, Repr

namespace Outcome
variable {α β : Type}

def thenRun (r : Outcome α) (next : α → Outcome β) : Outcome β :=
  match r with
  | .value x => next x
  | .cutoff => .cutoff
  | .unmatched => .unmatched
  | .fault err => .fault err

instance : Monad Outcome where
  pure := value
  bind := thenRun

def Reports (P : α → Prop) (C M : Prop) : Outcome α → Prop
  | .value x => P x
  | .cutoff => C
  | .unmatched => M
  | .fault _ => False

variable {P : α → Prop} {Q : β → Prop} {C M : Prop} {r : Outcome α} {f : α → Outcome β}

theorem Reports.bind (hr : Reports P C M r)
    (next : ∀ x, P x → Reports Q C M (f x)) : Reports Q C M (r >>= f) := by
  cases r with
  | value x => exact next x hr
  | _ => exact hr

theorem Reports.map {P' : α → Prop} {C' M' : Prop} (hr : Reports P C M r)
    (ret : ∀ x, P x → P' x) (wait : C → C') (miss : M → M') :
    Reports P' C' M' r := by
  cases r with
  | value x => exact ret x hr
  | cutoff => exact wait hr
  | unmatched => exact miss hr
  | fault => exact hr

/-- Evaluate fields or comparisons in increasing order. -/
def collect : {n : Nat} → (Fin n → Outcome α) → Outcome (Fin n → α)
  | 0, _ => .value Fin.elim0
  | _+1, xs =>
    xs 0 >>= fun a =>
    collect (fun i => xs i.succ) >>= fun tail =>
    .value (Fin.cases a tail)

theorem collect_reports {n : Nat} (pred : Fin n → α → Prop) (xs : Fin n → Outcome α)
    (h : ∀ i, Reports (pred i) C M (xs i)) :
    Reports (fun vs => ∀ i, pred i (vs i)) C M (collect xs) := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    rw [collect]
    apply (h 0).bind
    intro a ha
    apply (ih (fun i => pred i.succ) (fun i => xs i.succ) (fun i => h i.succ)).bind
    intro vs tail
    change ∀ i, pred i (Fin.cases a vs i)
    intro i
    induction i using Fin.cases with
    | zero => exact ha
    | succ i => exact tail i

/-- 'none' means that a pattern or guard failed and the next arm may run. -/
def first : {n : Nat} → (Fin n → Outcome (Option α)) → Outcome (Option α)
  | 0, _ => .value none
  | _+1, xs =>
    xs 0 >>= fun r =>
      match r with
      | some v => .value (some v)
      | none => first (fun i => xs i.succ)

def Attempt (P : α → Prop) (skip : Prop) : Option α → Prop
  | none => skip
  | some a => P a

theorem first_reports {n : Nat} (skip : Fin n → Prop) (xs : Fin n → Outcome (Option α))
    (h : ∀ i, Reports (Attempt P (skip i)) C M (xs i)) :
    Reports (Attempt P (∀ i, skip i)) C M (first xs) := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    rw [first]
    apply (h 0).bind
    rintro (_|a) ha
    · apply (ih (fun i => skip i.succ) (fun i => xs i.succ) (fun i => h i.succ)).map _ id id
      rintro (_|_) s
      · exact Fin.cases ha s
      · exact s
    · exact ha

end Outcome
end InvarGenT.Progress

namespace InvarGenT.Progress.Outcome
variable {α β : Type}

/-- Extra fuel can refine an unfinished result only. -/
def Refines (x y : Outcome α) := x = .cutoff ∨ x = y

theorem Refines.refl (x : Outcome α) : Refines x x := .inr rfl

theorem Refines.bind {x y : Outcome α} {f g : α → Outcome β}
    (h : Refines x y) (next : ∀ a, Refines (f a) (g a)) :
    Refines (x >>= f) (y >>= g) := by
  rcases h with hx|rfl
  · subst x
    exact .inl rfl
  cases x with
  | value a => exact next a
  | _ => exact .inr rfl

theorem collect_refines {n : Nat} {x y : Fin n → Outcome α} (h : ∀ i, Refines (x i) (y i)) :
    Refines (collect x) (collect y) := by
  induction n with
  | zero => exact .inr rfl
  | succ n ih =>
    rw [collect,collect]
    exact (h 0).bind fun _ =>
      (ih (x := fun i => x i.succ) (y := fun i => y i.succ) (fun i => h i.succ)).bind
        fun _ => .inr rfl

theorem first_refines {n : Nat} {x y : Fin n → Outcome (Option α)}
    (h : ∀ i, Refines (x i) (y i)) : Refines (first x) (first y) := by
  induction n with
  | zero => exact .inr rfl
  | succ n ih =>
    rw [first,first]
    apply (h 0).bind
    rintro (_|_)
    · exact ih (x := fun i => x i.succ) (y := fun i => y i.succ) (fun i => h i.succ)
    · exact .inr rfl

end InvarGenT.Progress.Outcome

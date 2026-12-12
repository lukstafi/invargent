import InvarGenT.Progress.Checked

namespace InvarGenT.Progress
open Runtime Outcome

namespace Outcome
variable {α : Type u} {β : Type}

def all (run : α → Outcome β) : List α → Outcome Unit
  | [] => .value ()
  | x::xs => run x >>= fun _ => all run xs

theorem all_reports {P : α → β → Prop} {C U : Prop} {run : α → Outcome β} {xs : List α}
    (h : ∀ x ∈ xs, Reports (P x) C U (run x)) :
    Reports (fun _ => ∀ x ∈ xs, ∃ v, P x v) C U (all run xs) := by
  induction xs with
  | nil => exact fun _ m => nomatch m
  | cons x xs ih =>
    rw [all]
    apply (h x (.head _)).bind
    intro v hv
    apply (ih (fun y m => h y (.tail _ m))).map _ id id
    intro _ tail y mem
    rcases List.mem_cons.mp mem with rfl|rest
    · exact ⟨v,hv⟩
    · exact tail y rest

theorem all_refines {f g : α → Outcome β} (xs : List α) (h : ∀ x, Refines (f x) (g x)) :
    Refines (all f xs) (all g xs) := by
  induction xs with
  | nil => exact .inr rfl
  | cons x xs ih =>
    rw [all,all]
    exact (h x).bind fun _ => ih

end Outcome

variable {V : Type} {heap : Heap V} {calls : Calls V} {foreign : Name → V}

/-- Test results are evaluated to Booleans. The type system does not
    prescribe which Boolean an individual test must return. -/
def Tested (heap : Heap V) (calls : Calls V) (δ : Store V) : Item → Prop
  | .recursive _ _ _ tests =>
    ∀ e ∈ tests, ∃ v, Eval heap calls δ e v ∧ ∃ b, heap v = .boolean b
  | _ => True

def Installed (heap : Heap V) (calls : Calls V) (foreign : Name → V)
    (ρ : Store V) (i : Item) (δ : Store V) :=
  Install heap calls foreign ρ i δ ∧ Tested heap calls δ i

inductive Loaded (heap : Heap V) (calls : Calls V) (foreign : Name → V) :
    Store V → List Item → Store V → Prop where
  | nil {ρ} : Loaded heap calls foreign ρ [] ρ
  | cons {ρ i δ items η} : Installed heap calls foreign ρ i δ →
      Loaded heap calls foreign δ items η → Loaded heap calls foreign ρ (i::items) η

def Pending (heap : Heap V) (calls : Calls V) (foreign : Name → V)
    (d : Nat) (ρ : Store V) (items : List Item) :=
  ∃ δ e, Focus heap calls foreign ρ items δ e ∧ Depth heap calls d δ e

inductive Uncovered (heap : Heap V) (calls : Calls V) (foreign : Name → V) :
    Store V → List Item → Prop where
  | export {ρ p σ rhs names v rest} :
      Eval heap calls ρ rhs v → (∀ vs, ¬ Matches heap p v vs) →
      Uncovered heap calls foreign ρ (.define p σ rhs names :: rest)
  | inside {ρ items δ e} : Focus heap calls foreign ρ items δ e → Exposed heap calls δ e →
      Uncovered heap calls foreign ρ items
  | later {ρ i δ items} : Install heap calls foreign ρ i δ →
      Uncovered heap calls foreign δ items → Uncovered heap calls foreign ρ (i::items)

namespace Machine
variable (M : Machine V) (foreign : Name → V)

def install (d : Nat) (ρ : Store V) : Item → Outcome (Store V)
  | .prim x _ => .value (ρ.push x (foreign x))
  | .define p _ rhs names =>
    M.run d ρ rhs >>= fun v =>
    match M.probe p v with
    | none => .unmatched
    | some vs => .value (ρ.publish vs names)
  | .recursive x _ rhs tests =>
    let δ := ρ.push x (M.recursive ρ x rhs)
    Outcome.all (M.run d δ) tests >>= fun _ => .value δ

def load (d : Nat) (ρ : Store V) : List Item → Outcome (Store V)
  | [] => .value ρ
  | i::rest => M.install foreign d ρ i >>= fun δ => load d δ rest

theorem install_refines {d k : Nat} (le : d ≤ k) (ρ : Store V) (i : Item) :
    Refines (M.install foreign d ρ i) (M.install foreign k ρ i) := by
  cases i with
  | prim => exact .inr rfl
  | define p _ rhs _ => exact (M.run_refines le ρ rhs).bind fun _ => .inr rfl
  | recursive _ _ _ tests =>
    exact (all_refines tests (M.run_refines le _)).bind fun _ => .inr rfl

theorem load_refines {d k : Nat} (le : d ≤ k) (ρ : Store V) (items : List Item) :
    Refines (M.load foreign d ρ items) (M.load foreign k ρ items) := by
  induction items generalizing ρ with
  | nil => exact .inr rfl
  | cons i _ ih => exact (M.install_refines foreign le ρ i).bind ih

end Machine
end InvarGenT.Progress

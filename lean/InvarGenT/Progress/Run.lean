import InvarGenT.Progress.Outcome
import InvarGenT.Progress.Match

namespace InvarGenT.Progress
open Runtime

abbrev Runner (V : Type) := Store V → Expr → Outcome V

namespace Machine
variable {V : Type} (M : Machine V)

def read (v : V) : Outcome Int :=
  match M.heap v with
  | .integer m => .value m
  | _ => .fault .shape

/-- A failing guard stops the current arm. -/
def compare (run : Runner V) (ρ : Store V) (l r : Expr) : Outcome (Option Unit) :=
  run ρ l >>= fun u =>
  run ρ r >>= fun v =>
  M.read u >>= fun m =>
  M.read v >>= fun n =>
  .value (if m ≤ n then none else some ())

def attempt (run : Runner V) (saved : Store V) (arg : V)
    (p : Pat) {m : Nat} (l r : Fin m → Expr) (e : Expr) : Outcome (Option V) :=
  match M.probe p arg with
  | none => .value none
  | some vs =>
    let ρ := saved.extend vs
    Outcome.first (fun i => M.compare run ρ (l i) (r i)) >>= fun
    | none => run ρ e >>= fun v => .value (some v)
    | some () => .value none

def dispatch (run : Runner V) (fn arg : V) : Outcome V :=
  match M.heap fn with
  | .primitive x =>
    match M.call x arg with
    | some v => .value v
    | none => .fault .primitive
  | .closure saved (.abs p _ l r e) =>
    Outcome.first (fun i => M.attempt run saved arg (p i) (l i) (r i) (e i)) >>= fun
    | none => .unmatched
    | some v => .value v
  | _ => .fault .shape

def step (run : Runner V) (ρ : Store V) : Expr → Outcome V
  | .var x => .value (ρ x)
  | .lit n => .value (M.integer n)
  | .add a b =>
    run ρ a >>= fun u =>
    run ρ b >>= fun v =>
    M.read u >>= fun m =>
    M.read v >>= fun n =>
    .value (M.integer (m+n))
  | .scale k a =>
    run ρ a >>= fun u =>
    M.read u >>= fun m =>
    .value (M.integer (k*m))
  | .ctor k args =>
    Outcome.collect (fun i => run ρ (args i)) >>= fun fields =>
    .value (M.block k fields)
  | .app f a =>
    run ρ f >>= fun fn =>
    run ρ a >>= fun arg =>
    M.dispatch run fn arg
  | .abs p m l r e => .value (M.closure ρ (.abs p m l r e))
  | .reject => .fault .reject
  | .assertLe a b e =>
    run ρ a >>= fun u =>
    run ρ b >>= fun v =>
    M.read u >>= fun m =>
    M.read v >>= fun n =>
    if m ≤ n then run ρ e else .fault .assertion
  | .assertEq a b e =>
    run ρ a >>= fun _ =>
    run ρ b >>= fun _ =>
    run ρ e
  | .letIn p rhs e =>
    run ρ rhs >>= fun v =>
    match M.probe p v with
    | some vs => run (ρ.extend vs) e
    | none => .unmatched
  | .letRec x _ rhs e =>
    run (ρ.push x (M.recursive ρ x rhs)) e

/-- Fuel measures nesting of evaluations. A strict sequence of sibling
    computations reuses the same depth budget at each position. -/
def run : Nat → Runner V
  | 0 => fun _ _ => .cutoff
  | n+1 => M.step (run n)

end Machine
end InvarGenT.Progress

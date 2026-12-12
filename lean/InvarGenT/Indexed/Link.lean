import InvarGenT.Indexed.Infer

namespace InvarGenT.Indexed
open Symbolic Runtime

/-- Bind each recursive definition around the client in source order.
    The client cannot use the function-argument invariant rule directly. -/
def link : List Definition → Code → Expr
  | [], e => e.erase
  | d :: ds, e => .letRec d.name d.schema.denotes d.body.erase (link ds e)

def validate (solve : Solver) (n : Nat) (labels : List Nat) (G : Globals) :
    List Definition → Code → TypeExpr → Bool
  | [], e, t => run solve n (e.gen labels G false [] t)
  | d :: ds, e, t =>
    d.check solve n labels G && validate solve n labels (d.extend G) ds e t

theorem linked {solve : Solver} {n : Nat} {labels : List Nat} {G : Globals}
    {ds : List Definition} {e : Code} {t : TypeExpr} (trust : Trusted solve)
    (ok : validate solve n labels G ds e t) (ρ : Val) :
    Typed (invariant labels) false (global G) (link ds e) (t.eval ρ) := by
  induction ds generalizing G with
  | nil => exact Code.generated (Γ := []) (G := G) (checked trust ok ρ)
  | cons d ds ih =>
    obtain ⟨ok,tail⟩ := (Bool.and_eq_true ..).mp ok
    have accepted := d.sound trust ok
    cases accepted with
    | recursive safe sat body _ =>
      have next := ih tail
      rw [d.extend_eq] at next
      exact .letRec safe body sat next

structure Job where
  signature : List Decl
  globals : Globals
  defs : List Definition
  main : Code
  expected : TypeExpr

namespace Job
variable (j : Job)

def check (solve : Solver) (n : Nat) :=
  validate solve n (result solve n j.signature) j.globals j.defs j.main j.expected

def program := link j.defs j.main
def inv (solve : Solver) (n : Nat) := invariant (result solve n j.signature)

theorem derives {solve : Solver} {n : Nat} (trust : Trusted solve) (ok : j.check solve n) :
    Context.Derives (j.inv solve n) false (fun _ : Val => global j.globals)
      j.program (fun ρ => j.expected.eval ρ) :=
  Context.reduction.mpr fun ρ => (gen_iff ..).mpr (linked trust ok ρ)

variable {V : Type} {heap : Heap V} {ext : External} {calls : Calls V}
    {solve : Solver} {n : Nat} {δ : Store V}

theorem safe (trust : Trusted solve) (ok : j.check solve n)
    (coverage : Covered heap (declared j.signature))
    (prims : Contract (j.inv solve n) ext heap calls)
    (start : Models (Has (j.inv solve n) ext heap) δ (global j.globals))
    {η f} (path : Reaches heap calls δ j.program η f) :
    ¬ Failure ext (j.inv solve n) heap calls η f :=
  Runtime.safety (accurate trust n coverage) prims
    ⟨_,_,_,start,linked trust ok (fun _ => 0)⟩ path

theorem preserves (trust : Trusted solve) (ok : j.check solve n)
    (coverage : Covered heap (declared j.signature))
    (prims : Contract (j.inv solve n) ext heap calls)
    (start : Models (Has (j.inv solve n) ext heap) δ (global j.globals))
    {v} (trace : Eval heap calls δ j.program v) (ρ : Val) :
    Has (j.inv solve n) ext heap v (j.expected.eval ρ) :=
  trace.preserves (accurate trust n coverage) prims start (linked trust ok ρ)

end Job
end InvarGenT.Indexed

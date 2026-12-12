import InvarGenT.Progress.Machine

namespace InvarGenT.Progress
open Runtime

/-- A path can follow a field or a name in a captured store.
    Function bodies and constructor declarations use small identities. -/
inductive Mark where
  | integer (n : Int)
  | boolean (b : Bool)
  | block (code : Nat)
  | closure (code : Nat)
  | primitive (x : Name)
  deriving DecidableEq, Repr

abbrev Address := List Nat → Mark

namespace Address

def cell (head : Mark) (children : Nat → Address) : Address
  | [] => head
  | i::path => children i path

def child (v : Address) (i : Nat) : Address := fun path => v (i::path)

def leaf (head : Mark) : Address := fun _ => head

def integer (n : Int) : Address := leaf (.integer n)
def boolean (b : Bool) : Address := leaf (.boolean b)
def primitive (x : Name) : Address := leaf (.primitive x)

end Address

/-- Identities are local to a table. Only the inverse law on supported
    objects is needed. There is no comparison on arbitrary schemes. -/
structure Table where
  tag : Ctor → Nat
  code : Expr → Nat
  blockAt : Nat → Option Ctor
  fnAt : Nat → Option Expr

namespace Table
open Address
variable (d : Table)

def scope : Scope where
  ctor k := d.blockAt (d.tag k) = some k
  fn e := d.fnAt (d.code e) = some e

structure Closed : Prop where
  blocks : ∀ i k, d.blockAt i = some k → d.scope.ctor k
  functions : ∀ i e, d.fnAt i = some e → d.scope.admits e

/-- A path with an unknown code denotes zero. Known cells never need
    this default, even on the infinite unfolding of a recursive value. -/
def heap (v : Address) : Node Address :=
  match v [] with
  | .integer n => .integer n
  | .boolean b => .boolean b
  | .primitive x => .primitive x
  | .block j =>
    match d.blockAt j with
    | some k => .block k fun i => child v i.val
    | none => .integer 0
  | .closure j =>
    match d.fnAt j with
    | some e => .closure (child v) e
    | none => .integer 0

def block (k : Ctor) (fields : Fin k.arity → Address) : Address :=
  cell (.block (d.tag k)) fun i => if h : i < k.arity then fields ⟨i,h⟩ else integer 0

def closure (ρ : Store Address) (e : Expr) : Address :=
  cell (.closure (d.code e)) ρ

variable {d} {k : Ctor} {e : Expr} {v : Address}

theorem observe_block (known : d.scope.ctor k) (root : v [] = .block (d.tag k)) :
    d.heap v = .block k fun i => child v i.val := by
  change d.blockAt (d.tag k) = some k at known
  simp only [heap,root,known]

theorem observe_closure (known : d.scope.fn e) (root : v [] = .closure (d.code e)) :
    d.heap v = .closure (child v) e := by
  change d.fnAt (d.code e) = some e at known
  simp only [heap,root,known]

theorem block_eq (fields : Fin k.arity → Address) (known : d.scope.ctor k) :
    d.heap (d.block k fields) = .block k fields := by
  rw [observe_block known rfl]
  congr 1
  funext i path
  exact congrFun (dif_pos i.isLt) path

theorem closure_eq (ρ : Store Address) (known : d.scope.fn e) :
    d.heap (d.closure ρ e) = .closure ρ e :=
  observe_closure known rfl

theorem Closed.covered (ok : d.Closed) : Covered d.heap d.scope.ctor := by
  intro v k fields eq
  unfold heap at eq
  split at eq <;> try contradiction
  all_goals split at eq <;> try contradiction
  rename_i h
  cases eq
  exact ok.blocks _ _ h

theorem Closed.supports (ok : d.Closed) : d.scope.supports d.heap := by
  intro v ρ e eq
  unfold heap at eq
  split at eq <;> try contradiction
  all_goals split at eq <;> try contradiction
  rename_i h
  cases eq
  exact ok.functions _ _ h

end Table
end InvarGenT.Progress

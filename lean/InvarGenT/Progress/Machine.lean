import InvarGenT.Progress.Scope

namespace InvarGenT.Progress
open Runtime

/-- Addresses live in one immutable heap. Allocators return addresses
    whose observations are specified by Storage below. -/
structure Machine (V : Type) where
  heap : Heap V
  tag : Ctor → Nat
  integer : Int → V
  block : (k : Ctor) → (Fin k.arity → V) → V
  closure : Store V → Expr → V
  recursive : Store V → Name → Expr → V
  call : Name → V → Option V

namespace Machine
variable {V : Type} (M : Machine V)

def calls : Calls V := fun x u v => M.call x u = some v

structure Storage (s : Scope) : Prop where
  known : Covered M.heap s.ctor
  distinct : ∀ {k j}, s.ctor k → s.ctor j → M.tag k = M.tag j → k = j
  closed : s.supports M.heap
  integer : ∀ n, M.heap (M.integer n) = .integer n
  block : ∀ k fields, s.ctor k → M.heap (M.block k fields) = .block k fields
  closure : ∀ ρ e, s.fn e → M.heap (M.closure ρ e) = .closure ρ e
  recursive : ∀ ρ x e, s.admits e → Structural e → e.RecValue (some x) →
    let v := M.recursive ρ x e
    Build M.heap (ρ.push x v) e v

/-- The safety theorem only assumes a postcondition on completed
    primitive calls. Progress also requires an available result. -/
structure Services (mode : Mode) (inv : Invariant) (ext : External) : Prop where
  accurate : AccurateAt mode inv ext M.heap
  contract : ContractAt mode inv ext M.heap M.calls
  available : ∀ x u a b, ext x a b → HasAt mode inv ext M.heap u a → ∃ v, M.calls x u v

end Machine
end InvarGenT.Progress

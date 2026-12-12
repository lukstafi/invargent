import InvarGenT.Loading

namespace InvarGenT.Progress
open Runtime

/-- Constructor and function identities in this program. Closure support
    accounts for imported functions and values returned by primitives. -/
structure Scope where
  ctor : Ctor → Prop
  fn : Expr → Prop

/-- The fragment represented by Build. A constructor field may contain a
    back edge. A recursive definition may not consist of one back edge. -/
def Structural : Expr → Prop
  | .var _ | .lit _ | .abs .. => True
  | .ctor _ fields => ∀ i, Structural (fields i)
  | _ => False

namespace Scope
variable (s : Scope)

def pattern : Pat → Prop
  | .wild | .bind _ => True
  | .both p q => pattern p ∧ pattern q
  | .ctor k fields => s.ctor k ∧ ∀ i, pattern (fields i)

def admits : Expr → Prop
  | .var _ | .lit _ | .reject => True
  | .add a b | .app a b => admits a ∧ admits b
  | .scale _ a => admits a
  | .ctor k args => s.ctor k ∧ ∀ i, admits (args i)
  | .abs p m l r e => s.fn (.abs p m l r e) ∧
      ∀ i, s.pattern (p i) ∧ (∀ j, admits (l i j)) ∧ (∀ j, admits (r i j)) ∧ admits (e i)
  | .assertLe a b e | .assertEq a b e => admits a ∧ admits b ∧ admits e
  | .letIn p rhs e => s.pattern p ∧ admits rhs ∧ admits e
  | .letRec _ _ rhs e => Structural rhs ∧ admits rhs ∧ admits e

def item : Item → Prop
  | .prim .. => True
  | .define p _ rhs _ => s.pattern p ∧ s.admits rhs
  | .recursive _ _ rhs tests => Structural rhs ∧ s.admits rhs ∧ ∀ e ∈ tests, s.admits e

def program (items : List Item) := ∀ i ∈ items, s.item i

variable {s} {V : Type} {heap : Heap V} {calls : Calls V}

def supports (s : Scope) (heap : Heap V) : Prop :=
  ∀ v ρ e, heap v = .closure ρ e → s.admits e

theorem direct {e f} (h : s.admits e) (d : Direct e f) : s.admits f := by
  cases d with
  | scale => exact h
  | addLeft | fn | leLeft | eqLeft => exact h.1
  | addRight | arg => exact h.2
  | field i => exact h.2 i
  | leRight | eqRight | rhs => exact h.2.1
  | leBody | eqBody => exact h.2.2

theorem visit (closed : s.supports heap)
    {ρ e δ f} (h : s.admits e) (step : Visit heap calls ρ e δ f) : s.admits f := by
  cases step with
  | direct d => exact direct h d
  | opening | recBody => exact h.2.2
  | arm i _ _ eq _ next =>
    have branch := (closed _ _ _ eq).2 i
    rcases next with ⟨j, rfl|rfl⟩|⟨rfl,_⟩
    · exact branch.2.1 j
    · exact branch.2.2.1 j
    · exact branch.2.2.2

theorem reaches (closed : s.supports heap)
    {ρ e δ f} (h : s.admits e) (path : Reaches heap calls ρ e δ f) : s.admits f := by
  induction path with
  | here => exact h
  | next _ step ih => exact visit closed ih step

theorem focus {ρ items foreign δ e} (h : s.program items)
    (atItem : Focus heap calls foreign ρ items δ e) : s.admits e := by
  induction atItem with
  | definition => exact (h _ (.head _)).2
  | test _ mem => exact (h _ (.head _)).2.2 _ mem
  | later _ _ ih => exact ih fun i hi => h i (.tail _ hi)

end Scope
end InvarGenT.Progress

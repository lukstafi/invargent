import InvarGenT.Progress.Depth
import InvarGenT.Progress.Reads
import InvarGenT.Progress.Program

namespace InvarGenT.Progress
open Runtime

structure Coverage where
  declared : Ctor → Prop
  possible : Ty → Prop

namespace Coverage
variable (P : Coverage)

/-- The downward fit premise bounds the candidate argument types. A
    direct negative body may be checked even when its pattern does not
    fit, so it cannot constrain the input to that pattern's datatype. -/
def clauses (A : Matrix) (e : Fin A.rows → Expr) :=
  ∀ t, (∀ i, e i = .reject ∨ (A.p i).Fits t) →
    (A.requiresInt → ∃ n, t = .int n) → ∃ d, A.covers P.declared P.possible d t

def binding (p : Pat) (body : Expr) :=
  ∀ t, (body = .reject ∨ p.Fits t) → ∃ d, (Matrix.opening p).covers P.declared P.possible d t

def total : Expr → Prop
  | .var _ | .lit _ | .reject => True
  | .add a b | .app a b => total a ∧ total b
  | .scale _ a => total a
  | .ctor _ args => ∀ i, total (args i)
  | .abs p m l r e => P.clauses ⟨p,m,l,r⟩ e ∧
      ∀ i, (∀ j, total (l i j)) ∧ (∀ j, total (r i j)) ∧ total (e i)
  | .assertLe a b e | .assertEq a b e => total a ∧ total b ∧ total e
  | .letIn p rhs e => P.binding p e ∧ total rhs ∧ total e
  | .letRec _ _ rhs e => total rhs ∧ total e

/-- For a generalized binding, one covered instance of the shared
    right-hand side suffices for the single runtime match. -/
def item : Item → Prop
  | .prim .. => True
  | .define p σ rhs _ => P.total rhs ∧ ∃ t d, σ t ∧ (Matrix.opening p).covers P.declared P.possible d t
  | .recursive _ _ rhs tests => P.total rhs ∧ ∀ e ∈ tests, P.total e

def program (items : List Item) := ∀ i ∈ items, P.item i

variable {V : Type} {heap : Heap V} {calls : Calls V}

structure Valid (R : Relation V) (heap : Heap V) : Prop where
  registered : Covered heap P.declared
  inhabited : ∀ v t, R v t → P.possible t
  closures : ∀ v saved e, heap v = .closure saved e → P.total e

variable {P} {R : Relation V}

theorem direct {e f} (h : P.total e) (d : Direct e f) : P.total f := by
  cases d with
  | scale => exact h
  | addLeft | fn | leLeft | eqLeft => exact h.1
  | addRight | arg => exact h.2
  | field i => exact h i
  | leRight | eqRight | rhs => exact h.2.1
  | leBody | eqBody => exact h.2.2

theorem visit (valid : P.Valid R heap) {ρ e δ f}
    (h : P.total e) (step : Visit heap calls ρ e δ f) : P.total f := by
  cases step with
  | direct d => exact direct h d
  | opening => exact h.2.2
  | recBody => exact h.2
  | arm i _ _ eq _ next =>
    have branch := (valid.closures _ _ _ eq).2 i
    rcases next with ⟨j, rfl|rfl⟩|⟨rfl,_⟩
    · exact branch.1 j
    · exact branch.2.1 j
    · exact branch.2.2

theorem reaches (valid : P.Valid R heap) {ρ e δ f}
    (h : P.total e) (path : Reaches heap calls ρ e δ f) : P.total f := by
  induction path with
  | here => exact h
  | next _ step ih => exact visit valid ih step

theorem focus {ρ items foreign δ e} (h : P.program items)
    (atItem : Focus heap calls foreign ρ items δ e) : P.total e := by
  induction atItem with
  | definition => exact (h _ (.head _)).1
  | test _ mem => exact (h _ (.head _)).2 _ mem
  | later _ _ ih => exact ih fun i hi => h i (.tail _ hi)

end Coverage
end InvarGenT.Progress

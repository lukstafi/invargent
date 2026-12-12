import InvarGenT.Lattice.Evaluate
import InvarGenT.Symbolic.Coordinates

namespace InvarGenT.Lattice
open Symbolic SortModel

def discrete (k : Nat) : Order where
  k := k
  le i j := i == j
  refl := by simp
  trans := by simp; intros; subst_vars; rfl

def Order.top (p : Order) : p.Expr := .lit (BitVec.allOnes (p.k+1))
def Order.bot (p : Order) : p.Expr := .lit (0 : BitVec (p.k+1))
def Order.meet (p : Order) (l r : p.Expr) : p.Expr := .app Order.Op.meet l r
def Order.join (p : Order) (l r : p.Expr) : p.Expr := .app Order.Op.join l r
def Order.eq (p : Order) (l r : p.Expr) : p.Formula := .atom (Test.eq l r)
def Order.leq (p : Order) (l r : p.Expr) : p.Formula := .atom (Test.le l r)

namespace Capture
abbrev one := discrete 1

def inner : one.Formula := .satEx [] (one.leq one.top (.var 0))

/-- The first coordinate of A can be zero. In that world the inner
    requirement fails, whatever fresh coordinate the query picks. -/
def original : one.Formula :=
  .ex [0] (.and (one.eq (.var 0) (.const 0)) inner)

def captured : one.Formula := .satEx [] (one.leq one.top (.const 0))

def pinned : one.Formula :=
  .all [1] (.imp [Test.eq (M := one.model) (.var 1) (.const 0)]
    (.satEx [] (one.leq one.top (.var 1))))

theorem direct_declined : (replace 0 (Term.const (M := one.model) 0)).apply inner = none := by
  rfl

theorem alias_used : aliasSubst 0 (Term.const (M := one.model) 0) 1 inner = some pinned := by
  rfl

theorem pin_correct (w : one.World) (ρ : Values one.model.language) :
    pinned.Holds w ρ ↔ original.Holds w ρ := by
  rw [aliasSubst_iff (by decide) (by simp [Term.reads])
    (by simp [inner,Order.leq,Order.top,Form.free,language,Test.reads,Term.reads,Name])
    alias_used]
  let b := binding 0 (Term.const (M := one.model) 0)
  refine Iff.trans ?_ (b.solve (xs := []) (by simp) (by simp [b,binding,Term.reads]) inner w ρ).symm
  have empty (τ : Values one.model.language) : write [] ρ τ = ρ := by funext; simp [write]
  simp only [empty]
  exact ⟨fun h => ⟨ρ,h⟩,fun h => h.choose_spec⟩

theorem reject : ¬ ∀ w ρ, original.Holds w ρ :=
  one.invalid (by decide) (by decide)

theorem accept_capture : ∀ w ρ, captured.Holds w ρ :=
  one.valid (by decide)

theorem reject_alias : ¬ ∀ w ρ, pinned.Holds w ρ :=
  one.invalid (by decide) (by decide)

/-- With a residual f, the equation e = f ∧ A cannot be hoisted. -/
def dependent : one.Formula :=
  .ex [0,1] (.and (one.eq (.var 0) (one.meet (.var 1) (.const 0))) inner)

def wrong : one.Formula :=
  .ex [1] (.satEx [] (one.leq one.top (one.meet (.var 1) (.const 0))))

theorem reject_dependent : ¬ ∀ w ρ, dependent.Holds w ρ :=
  one.invalid (by decide) (by decide)

theorem accept_wrong : ∀ w ρ, wrong.Holds w ρ :=
  one.valid (by decide)

/-- A model for the body exists. Only SatEx may use that model. -/
def ordinary : one.Formula := .ex [] (one.leq one.top (.const 0))

theorem reject_ordinary : ¬ ∀ w ρ, ordinary.Holds w ρ :=
  one.invalid (by decide) (by decide)

end Capture
end InvarGenT.Lattice

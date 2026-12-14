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

def abc : Order where
  k := 3
  le i j := i == j || (i == 0 && j == 1)
  refl := by simp
  trans := by
    intro i _ j _ l _ ij jl
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at *
    omega

private def t5Premise (m : SortModel) (meet : m.Op) : Test m :=
  .le (.var 0) (.app meet (.const 0) (.const 2))

private def t5Body (m : SortModel) (meet : m.Op) : Form m.language :=
  .and (.atom (t5Premise m meet)) (.atom (.le (.app meet (.const 1) (.var 0)) (.lit m.base)))

/-- T5 in CheckerTest binds e outside SatEx. The inner query can choose
    a fresh world, and it keeps the value of e. -/
def t5 : abc.Formula :=
  .all [0] (.imp [t5Premise abc.model .meet] (.satEx [] (t5Body abc.model .meet)))

theorem reject_t5 : ¬ ∀ w ρ, t5.Holds w ρ :=
  abc.invalid (by decide) (by decide)

private def rawConstant (w : BitVec 3) (c : Nat) : BitVec 4 :=
  BitVec.cons (w.getMsbD c) (bits abc.k fun i => abc.le i c)

private def unguarded : SortModel :=
  { abc.model with
    World := BitVec 3
    coord := rawConstant }

theorem t5_witness_not_up : ¬ abc.Up 0b101 := by decide

/-- Dropping the inner up-set guard admits the same world for every e
    satisfying the guarded outer premise. -/
theorem accept_t5_unguarded (w : abc.World) (ρ : Values abc.model.language)
    (pre : (t5Premise abc.model .meet).holds w ρ) :
    @Form.Holds unguarded.language (0b101 : BitVec 3) ρ (t5Body unguarded .meet) := by
  have check : ∀ (v : Fin 8) (e : Fin 16),
      (t5Premise unguarded .meet).holds (BitVec.ofFin v) (fun _ => BitVec.ofFin e) →
      (t5Body unguarded .meet).Holds (0b101 : BitVec 3) (fun _ => BitVec.ofFin e) := by
    change ∀ (v : Fin 8) (e : Fin 16),
      subset (BitVec.ofFin e) (rawConstant (BitVec.ofFin v) 0 &&& rawConstant (BitVec.ofFin v) 2) →
      subset (BitVec.ofFin e) (rawConstant 0b101 0 &&& rawConstant 0b101 2) ∧
      subset (rawConstant 0b101 1 &&& BitVec.ofFin e) 0
    unfold subset
    decide
  exact check w.val.toFin (ρ 0).toFin pre

end Capture
end InvarGenT.Lattice

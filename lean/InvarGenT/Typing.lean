import InvarGenT.Pattern

/- The annotated core, after the choices of recursive schemes, package
   constructors and openings have been made. A package introduction is
   an ordinary one-field constructor. An opening uses a constructor
   pattern. Gamma and the types here are evaluated at a fixed valuation. -/
namespace InvarGenT

inductive Expr where
  | var (x : Name)
  | lit (n : Int)
  | add (e f : Expr)
  | scale (c : Int) (e : Expr)
  | ctor (k : Ctor) (args : Fin k.arity → Expr)
  | app (f e : Expr)
  | abs {n : Nat} (patterns : Fin n → Pat) (count : Fin n → Nat)
      (left right : (i : Fin n) → Fin (count i) → Expr) (body : Fin n → Expr)
  | reject
  | assertLe (e f body : Expr)
  | assertEq (e f body : Expr)
  | letIn (p : Pat) (rhs body : Expr)
  | letRec (x : Name) (s : Scheme) (rhs body : Expr)

def Pat.names (x : Name) : Pat → Prop
  | .bind y => x = y
  | .wild => False
  | .both p q => p.names x ∨ q.names x
  | .ctor _ args => ∃ i, (args i).names x

namespace Expr

/- Value restriction for local and top-level recursion. A variable may
    refer to the recursive value under a constructor, or be shadowed by
    a binding, but the bare definition x = x is excluded. -/
mutual
  def Value : Expr → Prop
    | .var _ | .lit _ | .abs .. => True
    | .add a b => Value a ∧ Value b
    | .scale _ a => Value a
    | .ctor _ args => ∀ i, Value (args i)
    | .letIn _ a b => Value a ∧ Value b
    | .letRec x _ a b => RecValue (some x) a ∧ Value b
    | .app (.abs _ _ l r b) e =>
      Value e ∧ ∀ i, (∀ j, Value (l i j) ∧ Value (r i j)) ∧ Value (b i)
    | _ => False
  def RecValue (self : Option Name) : Expr → Prop
    | .abs .. => True
    | .var y => self ≠ some y
    | .ctor _ args => ∀ i, Value (args i)
    | .letIn p a b => Value a ∧
      ∀ next, (∀ x, next = some x ↔ self = some x ∧ ¬ p.names x) → RecValue next b
    | .letRec x _ a b =>
      RecValue (some x) a ∧ RecValue (if self = some x then none else self) b
    | _ => False
end

end Expr

abbrev Invariant := Ty → Prop

def Facts (inv : Invariant) (receives : Bool) (dom : Ty) (Δ : Bindings) : Prop :=
  receives = true → inv dom ∧ ∀ entry ∈ Δ, inv entry.2

/-- One derivation per call in the paper rules. The extension permits
    multiple derivations of one right-hand side under a numeric pattern. -/
inductive Mode where
  | single
  | shared

def Numeric (Δ : Bindings) := ∀ e ∈ Δ, ∃ n, e.2 = .int n

/- The flag c is true on the chain of abstractions directly under an annotated
    scheme. A subexpression at a type chosen by application gets false. -/
mutual
  inductive Judgment (inv : Invariant) : Mode → Bool → Env → Expr → Ty → Prop where
    | var {mode c} {Γ : Env} {x t} : Γ x t → Judgment inv mode c Γ (.var x) t
    | lit {mode c Γ} (n) : Judgment inv mode c Γ (.lit n) (.int n)
    | add {mode c Γ a b m n} : Judgment inv mode false Γ a (.int m) → Judgment inv mode false Γ b (.int n) →
        Judgment inv mode c Γ (.add a b) (.int (m+n))
    | scale {mode c Γ a n} (k) : Judgment inv mode false Γ a (.int n) →
        Judgment inv mode c Γ (.scale k a) (.int (k*n))
    | ctor {mode c Γ} {k : Ctor} {args : Fin k.arity → Expr} (a : k.Public) (b : k.Hidden) :
        k.guard a b → (∀ i, Judgment inv mode false Γ (args i) (k.field a b i)) →
        Judgment inv mode c Γ (.ctor k args) (k.result a)
    | app {mode c Γ f e s t} : Judgment inv mode false Γ f (.arr s t) → Judgment inv mode false Γ e s →
        Judgment inv mode c Γ (.app f e) t
    | abs {mode c Γ n} {p : Fin n → Pat} {m : Fin n → Nat}
        {l r : (i : Fin n) → Fin (m i) → Expr} {e : Fin n → Expr} {s t} :
        (∀ i, Branch inv mode c c Γ (p i) (l i) (r i) (e i) s t) →
        Judgment inv mode c Γ (.abs p m l r e) (.arr s t)
    | assertLe {mode c Γ a b e m n t} :
        Judgment inv mode false Γ a (.int m) → Judgment inv mode false Γ b (.int n) → m ≤ n →
        Judgment inv mode false Γ e t → Judgment inv mode c Γ (.assertLe a b e) t
    | assertEq {mode c Γ a b e u t} :
        Judgment inv mode false Γ a u → Judgment inv mode false Γ b u →
        Judgment inv mode false Γ e t → Judgment inv mode c Γ (.assertEq a b e) t
    | letIn {mode c Γ p rhs e s t} :
        Judgment inv mode false Γ rhs s → Branch inv mode false c Γ p Fin.elim0 Fin.elim0 e s t →
        Judgment inv mode c Γ (.letIn p rhs e) t
    | shared {c Γ p rhs e t} {I : Type} (first : I) (types : I → Ty) :
        (∀ i, Judgment inv .shared false Γ rhs (types i)) →
        (∀ i, Pat.Fits p (types i)) →
        (∀ i Δ, Pat.Binds p (types i) Δ → Numeric Δ) →
        (∀ Δ, (∀ i, Pat.Binds p (types i) Δ) → Judgment inv .shared c (Γ.extend Δ) e t) →
        Judgment inv .shared c Γ (.letIn p rhs e) t
    | letRec {mode c} {Γ : Env} {x} {s : Scheme} {rhs e t} :
        Expr.RecValue (some x) rhs →
        (∀ u, s u → Judgment inv mode true (Γ.push x s) rhs u) →
        (∃ u, s u) → Judgment inv mode c (Γ.push x s) e t →
        Judgment inv mode c Γ (.letRec x s rhs e) t

  /-- An impossible arm may forgo the pattern fit. Its binding premises
      still include the scrutinee type equation. -/
  inductive Branch (inv : Invariant) : Mode →
      Bool → Bool → Env → Pat → {m : Nat} → (Fin m → Expr) → (Fin m → Expr) →
        Expr → Ty → Ty → Prop where
    | arm {mode receives c Γ p m} {l r : Fin m → Expr} {e s t} :
        (e = .reject ∨ Pat.Fits p s) →
        (∀ Δ, Pat.Binds p s Δ → Facts inv receives s Δ →
          GuardChecks inv mode c (Γ.extend Δ) l r e t) →
        Branch inv mode receives c Γ p l r e s t

  /-- All comparisons must typecheck before their inequalities can be
      assumed. There is no typing constructor for reject. -/
  inductive GuardChecks (inv : Invariant) : Mode →
      Bool → Env → {m : Nat} → (Fin m → Expr) → (Fin m → Expr) → Expr → Ty → Prop where
    | guards {mode c Γ m} {l r : Fin m → Expr} {e t} (a b : Fin m → Int) :
        (∀ j, Judgment inv mode false Γ (l j) (.int (a j))) →
        (∀ j, Judgment inv mode false Γ (r j) (.int (b j))) →
        ((∀ j, a j ≤ b j) → Judgment inv mode c Γ e t) →
        GuardChecks inv mode c Γ l r e t
end

abbrev Typed (inv : Invariant) := Judgment inv .single
abbrev Clause (inv : Invariant) := Branch inv .single
abbrev Guarded (inv : Invariant) := GuardChecks inv .single

end InvarGenT

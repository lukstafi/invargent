import InvarGenT.Pattern

/- A first-order fragment of the annotated local schemes. Type variables
   and index variables with the same numeral are distinct. Coefficients
   and indices are integers. -/
namespace InvarGenT.Invariants

inductive Var where
  | ty (name : Nat)
  | num (name : Nat)
deriving DecidableEq

def Var.Carrier : Var → Type
  | .ty _ => Ty
  | .num _ => Int

abbrev Val := (x : Var) → x.Carrier

/-- Only the listed names get a new value. -/
def replace (ρ : Val) (xs : List Var) (ν : Val) : Val :=
  fun x => if x ∈ xs then ν x else ρ x

def Agree (ρ σ : Val) (xs : List Var) : Prop := ∀ x ∈ xs, ρ x = σ x

variable {ρ σ : Val} {xs ys : List Var}

theorem Agree.left (same : Agree ρ σ (xs ++ ys)) : Agree ρ σ xs :=
  fun x h => same x (List.mem_append_left _ h)

theorem Agree.right (same : Agree ρ σ (xs ++ ys)) : Agree ρ σ ys :=
  fun x h => same x (List.mem_append_right _ h)

inductive Index where
  | var (x : Nat)
  | const (n : Int)
  | add (a b : Index)
  | scale (k : Int) (a : Index)
  | min (a b : Index)
  | max (a b : Index)

namespace Index

def fv : Index → List Var
  | .var x => [.num x]
  | .const _ => []
  | .add a b | .min a b | .max a b => fv a ++ fv b
  | .scale _ a => fv a

def eval (ρ : Val) : Index → Int
  | .var x => ρ (.num x)
  | .const n => n
  | .add a b => eval ρ a + eval ρ b
  | .scale k a => k * eval ρ a
  | .min a b => Min.min (eval ρ a) (eval ρ b)
  | .max a b => Max.max (eval ρ a) (eval ρ b)

theorem stable (e : Index) (h : Agree ρ σ e.fv) : e.eval ρ = e.eval σ := by
  induction e with
  | const => rfl
  | var => exact h _ (List.mem_cons_self ..)
  | scale k a ih => exact congrArg (k * ·) (ih h)
  | add a b ih jh | min a b ih jh | max a b ih jh =>
    simp only [fv] at h
    simp only [eval, ih h.left, jh h.right]

end Index

inductive Annotation where
  | var (x : Nat)
  | int (n : Index)
  | bool
  | arr (s t : Annotation)
  | data (tag : Nat) {arity : Nat} (args : Fin arity → Annotation) (indices : List Index)

namespace Annotation

def fv : Annotation → List Var
  | .var x => [.ty x]
  | .int n => n.fv
  | .bool => []
  | .arr s t => fv s ++ fv t
  | .data _ args indices => (List.ofFn fun i => fv (args i)).flatten ++ indices.flatMap Index.fv

def eval (ρ : Val) : Annotation → Ty
  | .var x => ρ (.ty x)
  | .int n => .int (n.eval ρ)
  | .bool => .bool
  | .arr s t => .arr (eval ρ s) (eval ρ t)
  | .data tag args indices =>
    .data tag (List.ofFn fun i => eval ρ (args i)) (indices.map (Index.eval ρ))

theorem stable (e : Annotation) (h : Agree ρ σ e.fv) : e.eval ρ = e.eval σ := by
  induction e with
  | bool => rfl
  | var => exact h _ (List.mem_cons_self ..)
  | int n => exact congrArg Ty.int (n.stable h)
  | arr s t ih jh =>
    simp only [fv] at h
    simp only [eval, ih h.left, jh h.right]
  | data tag args indices ih =>
    simp only [fv] at h
    have params (i) : (args i).eval ρ = (args i).eval σ := by
      apply ih
      intro x hx
      exact h.left x (List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, hx⟩)
    have nums : indices.map (Index.eval ρ) = indices.map (Index.eval σ) := by
      apply List.map_congr_left
      intro n hn
      exact n.stable (fun x hx => h.right x (List.mem_flatMap.mpr ⟨n, hn, hx⟩))
    simp only [eval, params, nums]

end Annotation

inductive Test where
  | equal (s t : Annotation)
  | le (a b : Index)

namespace Test

def fv : Test → List Var
  | .equal s t => s.fv ++ t.fv
  | .le a b => a.fv ++ b.fv

def holds (ρ : Val) : Test → Prop
  | .equal s t => s.eval ρ = t.eval ρ
  | .le a b => a.eval ρ ≤ b.eval ρ

theorem stable (p : Test) (h : Agree ρ σ p.fv) : p.holds ρ ↔ p.holds σ := by
  cases p with
  | equal s t | le s t =>
    simp only [fv] at h
    simp only [holds, s.stable h.left, t.stable h.right]

end Test

structure Spec where
  params : List Var
  guard : List Test
  type : Annotation

namespace Spec

def names (s : Spec) := s.type.fv ++ s.guard.flatMap Test.fv

def admits (s : Spec) (ρ : Val) := ∀ p ∈ s.guard, p.holds ρ

theorem stable (s : Spec) (h : Agree ρ σ s.names) : s.admits ρ ↔ s.admits σ := by
  have same (p) (hp : p ∈ s.guard) : Test.holds ρ p ↔ Test.holds σ p :=
    p.stable (fun x hx => h.right x (List.mem_flatMap.mpr ⟨_, hp, hx⟩))
  exact ⟨fun a p hp => (same p hp).mp (a p hp), fun a p hp => (same p hp).mpr (a p hp)⟩

/-- A witness for a free variable is already fixed in ρ here. Only the
    declared parameters range over instances of the exported scheme. -/
def instances (s : Spec) (ρ : Val) : Scheme :=
  fun t => ∃ u, s.admits (replace ρ s.params u) ∧ t = s.type.eval (replace ρ s.params u)

end Spec
end InvarGenT.Invariants

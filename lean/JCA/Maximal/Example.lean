import JCA.Maximal.Ranked

namespace JCA.Maximal.Example
open Pattern

inductive Symbol where
  | atom (b : Bool)
  | pair
deriving DecidableEq, Repr

def rank : Symbol → Nat
  | .atom _ => 0
  | .pair => 2

abbrev Value := Tree rank
abbrev Term (X : Type) := Pattern rank X
abbrev Triple (X : Type) := Tuple rank 3 X

def c (b : Bool) : Value := .node (.atom b) Fin.elim0
def a := c false
def b := c true
def alphabet : Alphabet rank := ⟨a,.atom false,.atom true,by decide⟩

def args {T : Type} (x y : T) : Fin 2 → T := fun i => if i.val = 0 then x else y
def f (x y : Value) : Value := .node .pair (args x y)

variable {X : Type}
def pair (x y : Term X) : Term X := .node .pair (args x y)

def triple {T : Type} (x y z : T) : Fin 3 → T :=
  fun i => if i.val = 0 then x else if i.val = 1 then y else z

def U (_ : Fin 3) := False
instance : DecidablePred U := fun _ => isFalse id
def D (i : Bool) : Constraint rank (Fin 3) := [⟨hole 1,pair (lift (c i)) (hole 0)⟩]
def C (i : Bool) : Constraint rank (Fin 3) := [⟨hole 2,lift (c i)⟩]
def rows := [false,true]
theorem all : ∀ i, i ∈ rows := by decide

@[simp] theorem eval_pair (θ : X → Value) (x y : Term X) :
    (pair x y).eval θ = f (x.eval θ) (y.eval θ) := by
  rw [pair,eval,f]
  congr 1
  funext i
  unfold args
  split <;> rfl

@[simp] theorem sub_pair {Y : Type} (σ : X → Term Y) (x y : Term X) :
    (pair x y).sub σ = pair (x.sub σ) (y.sub σ) := by
  rw [pair,sub,pair]
  congr 1
  funext i
  unfold args
  split <;> rfl

@[simp] theorem premise (i : Bool) (g : Fin 3 → Value) :
    Holds (D i) g ↔ g 1 = f (c i) (g 0) := by simp [Holds,D,eval]

@[simp] theorem conclusion (i : Bool) (g : Fin 3 → Value) :
    Holds (C i) g ↔ g 2 = c i := by simp [Holds,C,eval]

theorem neq : a ≠ b := fun h => Bool.noConfusion (Symbol.atom.inj (Tree.node.inj h).1)

theorem inject {x y u v} (e : f x y = f u v) : x = u ∧ y = v := by
  have eq : args x y = args u v := eq_of_heq (Tree.node.inj e).2
  exact ⟨congrFun eq 0,congrFun eq 1⟩

/-- Seed x = z = s and y = f(s,s). -/
def seed : Triple Nat := triple (hole 0) (pair (hole 0) (hole 0)) (hole 0)

/-- y = f(z,p) with p free. -/
def first : Triple Nat := triple (hole 0) (pair (hole 1) (hole 2)) (hole 1)

/-- y = f(x,z). -/
def second : Triple Nat := triple (hole 0) (pair (hole 0) (hole 1)) (hole 1)

/-- x = z and y = f(p,p). -/
def third : Triple Nat := triple (hole 0) (pair (hole 1) (hole 1)) (hole 0)

def result := patterns U rows D C a seed

end JCA.Maximal.Example

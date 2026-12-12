import JCA.RationalTransfer.Finite
import JCA.BinarySignature
import JCA.RationalTrees.Graph

namespace JCA.RationalTrees

structure Monitor (X : Type) where
  watch : X
  flip : Bool
  twin : Bool
  deriving DecidableEq

inductive Letter (X : Type) where
  | atom | fork | tick | cons | nil
  | payload (m : Monitor X) (b : Bool) (i : Idx)
  | tag (m : Monitor X) (b : Bool) (i : Idx)
  | clock (m : Monitor X) (b : Bool) (i : Idx)
  deriving DecidableEq

variable {X : Type}

def arity : Letter X → Nat
  | .fork => 2
  | .tick => 1
  | .cons => 4
  | _ => 0

abbrev T (X : Type) := Rational.Tree (arity (X := X))

def original (b : Bool) : Letter X := if b then .fork else .atom

theorem original_rank (b : Bool) : arity (original (X := X) b) = JCA.Binary.Signature.arity b :=
  by cases b <;> rfl

abbrev Old (t : T X) := JCA.RationalTransfer.Finite original original_rank t

def atom : T X := .node .atom (fun i => nomatch i)
def fork (x y : T X) : T X := .node .fork (fun i => if i.val = 0 then x else y)

inductive HasAtom : T X → Prop where
  | atom : HasAtom atom
  | left {x y : T X} : HasAtom x → HasAtom (fork x y)
  | right {x y : T X} : HasAtom y → HasAtom (fork x y)

def nil : T X := .node .nil (fun i => nomatch i)
def leaf (m : Monitor X) (b : Bool) (i : Idx) : T X :=
  .node (.payload m b i) (fun j => nomatch j)
def tag (m : Monitor X) (b : Bool) (i : Idx) : T X :=
  .node (.tag m b i) (fun j => nomatch j)
def zero (m : Monitor X) (b : Bool) (i : Idx) : T X :=
  .node (.clock m b i) (fun j => nomatch j)
def tick (u : T X) : T X := .node .tick (fun _ => u)
def time (m : Monitor X) (b : Bool) (i : Idx) : Nat → T X
  | 0 => zero m b i
  | n+1 => tick (time m b i n)

def four {A : Type} (t c d u : A) (i : Fin 4) : A :=
  if i.val = 0 then t else if i.val = 1 then c else if i.val = 2 then d else u

def cons (t c d u : T X) : T X := .node .cons (four t c d u)

end JCA.RationalTrees

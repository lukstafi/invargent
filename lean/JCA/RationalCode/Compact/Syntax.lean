import JCA.BinaryCode.Forward.Context
import JCA.BinaryCode.Coiter

namespace JCA.RationalCode.Compact
open RationalReplay

inductive Letter where
  | zero
  | bin (b : Bool)
  deriving DecidableEq

def arity : Letter → Nat
  | .zero => 0
  | .bin _ => 2

abbrev T := Rational.Tree arity
abbrev Form (X : Type) := Pattern arity X

structure Ops (A : Type) where
  zero : A
  pair : Bool → A → A → A

variable {S X A : Type} {r : S → Nat}

def choose (x y : A) (i : Fin 2) := if i.val = 0 then x else y

def syn : Ops (Form X) where
  zero := .node .zero Fin.elim0
  pair b x y := .node (.bin b) (choose x y)

def tree : Ops T where
  zero := .node .zero Fin.elim0
  pair b x y := .node (.bin b) (choose x y)

namespace Ops
variable (o : Ops A)

/-- Every left spine in a stack ends in zero and uses only false.
    Right children are unrestricted. -/
def stack : (n : Nat) → (Fin n → A) → A
  | 0,_ => o.zero
  | n+1,args => o.pair false (stack n (args ∘ Fin.succ)) (args 0)

/-- Key digits use the right spine. A zero first child keeps each digit
    distinct from a slot even when their binary constructors agree. -/
def num (n : Nat) : A :=
  if n = 0 then o.zero else o.pair (decide (n % 2 = 1)) o.zero (num (n / 2))
termination_by n
decreasing_by omega

def key (n : Nat) := o.pair true o.zero (o.num n)

end Ops

/-- The two pins at each slot need opposite phases. Neither phase
    restricts the arities of the source symbols. -/
structure Code (r : S → Nat) where
  tag : S → Nat
  inj : ∀ {f g}, tag f = tag g → f = g
  phase : S → Bool
  base : S
  nullary : r base = 0

namespace Code
variable (c : Code r)

def node (o : Ops A) (f : S) (args : Fin (r f) → A) :=
  o.pair (c.phase f) (o.key (c.tag f)) (o.stack (r f) args)

def template : BinaryCode.Template r arity :=
  fun f => ⟨.bin (c.phase f),
    choose (syn.key (c.tag f)) (syn.stack (r f) Pattern.hole)⟩

def term : Pattern r X → Form X
  | .hole x => .hole x
  | .node f a => ((c.template f).sub fun i => term (a i)).term

def pin (p : Pin r X) : Pin arity X :=
  (c.template p.head).sub fun i => c.term (p.args i)

def equations (C : Constraint r X) : Constraint arity X :=
  C.map fun e => ⟨c.term e.lhs,c.term e.rhs⟩

end Code
end JCA.RationalCode.Compact

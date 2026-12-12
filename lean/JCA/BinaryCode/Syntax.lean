import JCA.BinarySignature
import JCA.RationalReplay

namespace JCA.BinaryCode
open RationalReplay

abbrev bit := Binary.Signature.arity
abbrev B := Rational.Tree bit
abbrev Term (X : Type) := Pattern bit X

structure Ops (A : Type) where
  atom : A
  fork : A → A → A

variable {A S X Q : Type} {r : S → Nat}

def bin : Ops B where
  atom := .node false (fun i => nomatch i)
  fork l u := .node true fun i => if i.val = 0 then l else u

def syn : Ops (Term X) where
  atom := .node false (fun i => nomatch i)
  fork l u := .node true fun i => if i.val = 0 then l else u

namespace Ops
variable (o : Ops A)

def pair (x y : A) := o.fork (o.fork (o.fork o.atom x) o.atom) y

def label : Nat → A
  | 0 => o.fork o.atom o.atom
  | k+1 => o.fork o.atom (label k)

def pack : List A → A
  | [] => o.atom
  | x :: xs => o.pair x (pack xs)

def layer (k : Nat) (t : A) := o.fork (o.label 0) (o.pair (o.label k) t)

def wrap (k : Nat) : Nat → A → A
  | 0, t => t
  | n+1, t => o.layer k (wrap (k+1) n t)

end Ops

structure Code (r : S → Nat) where
  symbols : List S
  complete : ∀ f, f ∈ symbols
  tag : S → Nat
  size : Nat
  small : ∀ f, tag f < size
  inj : ∀ {f g}, tag f = tag g → f = g
  stop : S → Bool
  nullary : ∀ f, stop f = true → r f = 0
  base : S
  base_stop : stop base = true

def Joint (l u : Q → Pin r X) (C D : Constraint r (Q ⊕ X)) :=
  ∃ v w, Row l C v ∧ Row u D w ∧
    ∀ x, Generated (ports l v) (ports u w) (v x) (w x)

namespace Code
variable (K : Code r)

def body (o : Ops A) (f : S) (args : Fin (r f) → A) :=
  o.pair (o.label (K.tag f)) (o.pack (List.ofFn args))

def node (o : Ops A) (f : S) (args : Fin (r f) → A) :=
  if K.stop f then o.wrap 0 (K.tag f) o.atom else o.wrap 0 K.size (K.body o f args)

def endpoint (o : Ops A) (f g : S) (args : Fin (r f) → A) :=
  if K.stop f then o.atom else o.wrap (K.tag g) (K.size-K.tag g) (K.body o f args)

def term : Pattern r X → Term X
  | .hole x => .hole x
  | .node f args => K.node syn f (fun i => term (args i))

def map (D : Constraint r X) : Constraint bit X :=
  D.map fun e => ⟨K.term e.lhs,K.term e.rhs⟩

def asPin : Term X → Pin bit X
  | .node f args => ⟨f,args⟩
  | .hole _ => ⟨false,fun i => nomatch i⟩

def pin (p q : Pin r X) : Pin bit X :=
  asPin (K.endpoint syn p.head q.head (fun i => K.term (p.args i)))

def side (l u : Q → Pin r X) := fun q => K.pin (l q) (u q)

end Code
end JCA.BinaryCode

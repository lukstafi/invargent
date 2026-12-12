import JCA.StackLog.Projection

namespace JCA.TwoRigid
open Chains
variable {C S : Type}

structure Spec (C S : Type) where
  machine : TreeTest.Machine C S
  accept : S
  view : Bool → C → Data C

inductive Symbol (C S : Type) where
  | input (c : C)
  | output (b : Bool) (c : C)
  | check (i : Bool) (s : S)
  | ok (b i : Bool)
  | test (i : Bool) (c : C)
  | emit (b : Bool) (c : C)
  | plain (b i : Bool) (c : C)
  | guard
  deriving DecidableEq

abbrev Raw (C S : Type) := Data (Symbol C S)

def inject {D : Type} (f : C → D) : Data C → Data D
  | .leaf c => .leaf (f c)
  | .fork x y => .fork (inject f x) (inject f y)

abbrev src (t : Data C) : Raw C S := inject .input t
abbrev dst (b : Bool) (t : Data C) : Raw C S := inject (.output b) t

namespace Spec
variable (P : Spec C S)

def project (b : Bool) := StackLog.Projection.apply (P.view b)

def atom (side : Bool) : Symbol C S → Raw C S
  | .test i c => if side then .leaf (.check i (P.machine.leaf c)) else .leaf (.input c)
  | .emit b c => if side then dst b (P.view b c) else .leaf (.input c)
  | .plain b i c => if side then .leaf (.output b c) else .leaf (.ok b i)
  | a => .leaf a

def left : Raw C S → Raw C S → Raw C S
  | .leaf (.ok b i), .leaf (.ok c j) =>
    if b = c ∧ i = j then .leaf (.ok b i) else .fork (.leaf (.ok b i)) (.leaf (.ok c j))
  | x,y => .fork x y

def right : Raw C S → Raw C S → Raw C S
  | .leaf (.check i s), .leaf (.check j t) =>
    if i = j then .leaf (.check i (P.machine.fork s t))
    else .fork (.leaf (.check i s)) (.leaf (.check j t))
  | x,y => .fork x y

def join (side : Bool) := if side then P.right else left

def read (side : Bool) : Raw C S → Raw C S
  | .leaf a => P.atom side a
  | .fork l r => P.join side (read side l) (read side r)

def Linked (x y : Raw C S) := ∃ t, P.read false t = x ∧ P.read true t = y

end Spec

end JCA.TwoRigid

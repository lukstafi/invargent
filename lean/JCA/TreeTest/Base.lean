import JCA.Chains.Source

/- Deterministic bottom-up tree automata on the source terms of the
   rigid equality reduction. States need not be reachable. -/
namespace JCA.TreeTest
open Chains

structure Machine (C S : Type) where
  constants : Binary.Cover C
  states : Binary.Cover S
  leaf : C → S
  fork : S → S → S

variable {C S X : Type}

def Machine.eval (M : Machine C S) : Data C → S
  | .leaf c => M.leaf c
  | .fork l r => M.fork (M.eval l) (M.eval r)

/-- One rigid goal. The ground equations are local to the goal. -/
structure Goal (C X : Type) where
  rules : List (Hyp C)
  lhs : Term C X
  rhs : Term C X

def Goal.Holds (G : Goal C X) (d : X → Data C) :=
  Equates G.rules (value d G.lhs) (value d G.rhs)

end JCA.TreeTest

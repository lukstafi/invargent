import JCA.TwoRigid.Base

namespace JCA.TwoVars
open Chains TwoRigid
variable {C S : Type}

def merge (side : Bool) : Symbol C S → Symbol C S
  | .output b c => .output (if side then false else b) c
  | a => a

def erase (side : Bool) : Raw C S → Raw C S := inject (merge side)

def read (P : Spec C S) (side : Bool) (t : Raw C S) := erase side (P.read side t)

def Linked (P : Spec C S) (x y : Raw C S) :=
  ∃ t, read P false t = x ∧ read P true t = y

theorem read_left (P : Spec C S) (t : Raw C S) : read P false t = P.read false t := by
  suffices ∀ u : Raw C S, erase false u = u from this _
  intro u
  induction u with
  | leaf a => cases a <;> rfl
  | fork l r ih jh => change Data.fork (erase false l) (erase false r) = _; rw [ih,jh]

inductive Picks (P : Spec C S) : Data C → Data C → Prop
  | leaf (b : Bool) (c : C) : Picks P (.leaf c) (P.view b c)
  | fork {s t u v} : Picks P s t → Picks P u v → Picks P (.fork s u) (.fork t v)

end JCA.TwoVars

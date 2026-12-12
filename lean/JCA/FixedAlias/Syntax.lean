import JCA.TinyRigid.Short

namespace JCA.FixedAlias
open Chains TwoRigid TwoVars.ShortLean
open TinyRigid (Bin Query)
variable {C S : Type} (P : Spec C S)

def a : Bin := .leaf ()
def high : Bin := .fork (.fork a a) a
def aliasRule : Hyp Unit := (high,a)
def bit (b : Bool) : Bin := if b then high else a

def index (n : Nat) := RigidCode.digit () (n+2)
def selectPort (c : C) (x y : Bool) : Symbol C S :=
  if x then .emit y c else .test false c

variable [DecidableEq C] [DecidableEq S]

def gate (c : C) (x y : Bool) : Bin :=
  .fork (index (P.machine.constants.number c)) (.fork (bit x) (bit y))

/-- The test and both emitters for a token share the same left child.
    Changing a bit costs at most one use of the single alias. -/
def atom : Symbol C S → Bin
  | .test false c => gate P c false false
  | .emit b c => gate P c true b
  | s => .fork (index (P.symbols.number s)) a

def code : Raw C S → Bin
  | .leaf s => atom P s
  | .fork l r => .fork (code l) (code r)

def table : Bool → List (Hyp Unit)
  | false => [aliasRule]
  | true => (rules P true).map fun h => (code P h.1,code P h.2)

theorem low (b : Bool) : Equates [aliasRule] (bit b) a := by
  cases b
  · exact .refl _
  · exact .hyp aliasRule (.head _)

theorem liftRule (b : Bool) {e : Hyp (Symbol C S)} (h : e ∈ rules P b) :
    Equates (table P b) (code P e.1) (code P e.2) := by
  cases b with
  | false =>
    obtain ⟨c,i,rfl⟩ := (left_rules P e).mp h
    exact .fork (.refl _) (.fork (low true) (low i))
  | true =>
    exact .hyp (code P e.1,code P e.2) (List.mem_map.mpr ⟨e,h,rfl⟩)

theorem forward {b : Bool} {s t : Raw C S} (h : Equates (rules P b) s t) :
    Equates (table P b) (code P s) (code P t) := by
  induction h with
  | refl => exact .refl _
  | hyp _ h => exact liftRule P _ h
  | symm _ ih => exact .symm ih
  | trans _ _ l r => exact .trans l r
  | fork _ _ l r => exact .fork l r

end JCA.FixedAlias

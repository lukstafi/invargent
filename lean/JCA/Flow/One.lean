import JCA.Flow.Trace
import JCA.FixedAlias.Fixed

namespace JCA.Flow
open Chains TwoRigid
variable {C S : Type} (D : Spec C S)

open FixedAlias
open TinyRigid (Bin Query)
variable (z : Data C) [DecidableEq C] [DecidableEq S]

def header : Value C S := .leaf (.check false (spec D z).accept)
def raw (x : Data C) : Value C S := dst false (paint 0 x)
def input (x : Data C) := code (spec D z) (raw x)
def body := (K,code (spec D z) (header D z)) :: table (spec D z) true

omit [DecidableEq C] [DecidableEq S] in
theorem raw_inj {x y : Data C} (e : raw (S := S) x = raw y) : x = y :=
  paint_inj (Five.dst_inj e)

theorem input_inj {x y : Data C} (e : input D z x = input D z y) : x = y := by
  have h := congrArg (read (spec D z)) e
  rw [input,input,decode,decode] at h
  exact raw_inj (congrArg Reading.tree h)

theorem query_iff (x : Data C) :
    Query (table (spec D z)) (code (spec D z) (header D z)) (input D z x) ↔ Run D x z := by
  rw [input,reduction,← TinyRigid.query_iff (spec D z).symbols .guard]
  exact reach D z x

theorem ask_iff (x : Data C) :
    Ask ((G,input D z x) :: body D z) ↔ Run D x z := by
  change Query (move (spec D z) (header D z) (raw x)) K G ↔ _
  rw [fixed_goals (spec D z) (header D z) (raw x) rfl (outputs ..),← TinyRigid.query_iff (spec D z).symbols .guard]
  exact reach D z x

end JCA.Flow

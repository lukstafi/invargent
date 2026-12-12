import JCA.FixedAlias.Move
import JCA.FixedAlias.Stream
import JCA.TinyRigid.RuleSize

namespace JCA.FixedAlias
open Chains TwoRigid TwoVars.ShortLean
open TinyRigid (Bin Query)
variable {C S : Type} (P : Spec C S)

open Turing Turing.Diagonal
variable {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : Machine Q A) (qs : Binary.Cover Q) (as : Binary.Cover A)

def rest := (K,header M qs as) :: hypotheses M qs as true

/-- A query with a single parameter, the second list of ground equations. -/
def Ask (R : List (Hyp Unit)) :=
  ∃ x y, Equates [aliasRule] y (.fork x x) ∧ Equates R y (.fork K (.fork G x))

def list (w : List A) := (G,stream M qs as w) :: rest M qs as

theorem list_inj {v w : List A} (e : list M qs as v = list M qs as w) : v = w :=
  stream_inj M qs as (Prod.mk.inj (List.cons.inj e).1).2

theorem ask_iff (w : List A) : Ask (list M qs as w) ↔ M.Halts w := by
  rw [list,online]
  let P := TinyRigid.P M qs as
  let h := TinyRigid.accept M qs as
  let t := TinyRigid.raw M qs as w
  change Query (move P h t) K G ↔ _
  rw [fixed_goals P h t rfl (outputs ..),← TinyRigid.query_iff P.symbols .guard]
  exact TwoVars.ShortLean.halting M qs as w

def problem (R : List (Hyp Unit)) : RigidCode.Instance :=
  TinyRigid.system ⟨[()],fun _ => .head _⟩ () (fun i => if i then R else [aliasRule]) K G

theorem problem_iff (R : List (Hyp Unit)) : RigidCode.Yes (problem R) ↔ Ask R :=
  TinyRigid.query_iff ..

def reduce (p : Program) := list p.machine p.statesCover p.alphabet (p.word p.encode)

theorem self (p : Program) : Ask (reduce p) ↔ p.Self :=
  ask_iff p.machine p.statesCover p.alphabet _

theorem no_list_decider : ¬ ∃ d : Decider, d.Decides reduce Ask :=
  Diagonal.no_decider reduce Ask self

theorem no_list_negative : ¬ ∃ r : Program, r.Recognizes reduce (fun i => ¬ Ask i) :=
  Diagonal.no_complement reduce Ask self

theorem overhead (w : List A) :
    (problem (list M qs as w)).writtenSize = (target M qs as w).writtenSize + 34 := by
  rw [problem,target,TinyRigid.system_size,TinyRigid.system_size]
  have szK : K.nodes = 7 := rfl
  have szG : G.nodes = 9 := rfl
  simp only [list,rest,online,if_true,Bool.false_eq_true,if_false,hypotheses,table,
    List.cons_append,List.nil_append,Spec.ruleNodes_cons,List.length_cons,szK,szG]
  omega

end JCA.FixedAlias

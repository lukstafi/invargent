import JCA.FixedAlias.RuleIndices

/- Compute the right-hand presentation size by summing weights over
   the original machine. This avoids expanding unary codes and
   materializing the quadratic list of transition equations. -/
namespace JCA.FixedAlias
open Chains TwoRigid TwoVars.ShortLean
variable {C S : Type} (P : Spec C S) [DecidableEq C] [DecidableEq S]

def checkCost (s : S) :=
  2 * (5 + 11 * P.machine.constants.items.length + P.machine.states.number s) + 7

theorem state_nodes (s : S) : (code P (state s)).nodes = checkCost P s := by
  change (Data.fork (index (P.symbols.number (.check false s))) a).nodes = _
  rw [Data.nodes,index_nodes,a,Data.nodes,check_number]
  rfl

def outputCost : Data C → Nat
  | .leaf c => 2 * (5 + 9 * P.machine.constants.items.length +
      P.machine.constants.number c) + 7
  | .fork l r => outputCost l + outputCost r + 1

theorem dst_nodes (t : Data C) : (code P (dst false t)).nodes = outputCost P t := by
  induction t with
  | leaf c =>
    change (Data.fork (index (P.symbols.number (.output false c))) a).nodes = _
    rw [Data.nodes,index_nodes,a,Data.nodes,output_number]
    rfl
  | fork l r ih jh =>
    change (code P (dst false l)).nodes + (code P (dst false r)).nodes + 1 = _
    rw [ih,jh]
    rfl

omit [DecidableEq S] in
private theorem test_nodes (c : C) :
    (gate P c false false).nodes = 2 * P.machine.constants.number c + 9 := by
  rw [gate_nodes,bit_nodes]
  rfl

def entryCost (c : C) :=
  6 * P.machine.constants.number c + 39 + checkCost P (P.machine.leaf c) +
    outputCost P (P.view false c) + outputCost P (P.view true c)

def transitionCost (s t : S) :=
  checkCost P s + checkCost P t + 1 + checkCost P (P.machine.fork s t)

def groundCost :=
  (P.machine.constants.items.map (entryCost P)).sum +
  (P.machine.states.items.map fun s =>
    (P.machine.states.items.map (transitionCost P s)).sum).sum

private def pairCode (e : Hyp (Symbol C S)) : Hyp Unit := (code P e.1,code P e.2)

private theorem entries (xs : List C) :
    Spec.ruleNodes ((xs.flatMap fun c =>
      [(test c,state (P.machine.leaf c)),(port false c,dst false (P.view false c)),
        (port true c,dst false (P.view true c))]).map (pairCode P)) =
      (xs.map (entryCost P)).sum := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons,List.map_append,Spec.ruleNodes_append,ih,List.map_cons (f := entryCost P),List.sum_cons]
    apply congrArg (· + _)
    simp only [List.map_cons,List.map_nil,Spec.ruleNodes_cons,pairCode,state_nodes,dst_nodes]
    have ht : (code P (test c)).nodes = 2 * P.machine.constants.number c + 9 := test_nodes P c
    have h (b : Bool) : (code P (port b c)).nodes =
        2 * P.machine.constants.number c + 7 + 5 + (if b then 5 else 1) := by
      change (gate P c true b).nodes = _
      rw [gate_nodes,bit_nodes,bit_nodes,if_pos rfl]
    rw [ht,h,h,entryCost,if_pos rfl,if_neg (by decide),
      show Spec.ruleNodes (A := Unit) [] = 0 by rfl]
    omega

private theorem rows (xs : List S) :
    Spec.ruleNodes ((xs.flatMap fun s => P.machine.states.items.map fun t =>
      (Data.fork (state s) (state t),state (P.machine.fork s t))).map (pairCode P)) =
    (xs.map fun s => (P.machine.states.items.map (transitionCost P s)).sum).sum := by
  have row (s : S) (ys : List S) :
      Spec.ruleNodes ((ys.map fun t =>
        (Data.fork (state s) (state t),state (P.machine.fork s t))).map (pairCode P)) =
      (ys.map (transitionCost P s)).sum := by
    induction ys with
    | nil => rfl
    | cons t ts ih =>
      rw [List.map_cons,List.map_cons,Spec.ruleNodes_cons,ih,List.map_cons,List.sum_cons]
      change (code P (.fork (state s) (state t))).nodes +
        (code P (state (P.machine.fork s t))).nodes + _ = _
      rw [code,Data.nodes,state_nodes,state_nodes,state_nodes]
      rfl
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    rw [List.flatMap_cons,List.map_append,Spec.ruleNodes_append,ih,List.map_cons,List.sum_cons,row]

theorem right_nodes : Spec.ruleNodes (table P true) = groundCost P := by
  change Spec.ruleNodes ((leaves P ++ transitions P).map (pairCode P)) = _
  rw [List.map_append,Spec.ruleNodes_append,leaves,transitions,entries,rows]
  rfl

end JCA.FixedAlias

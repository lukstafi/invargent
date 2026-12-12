import JCA.FixedAlias.Reduction
import JCA.TinyRigid.RuleBound

/- The one left hypothesis costs six nodes. On the right, the test
   and emitters use a short token index, leaving room for the two
   control bits within the ordinary bound for a marked constant. -/
namespace JCA.FixedAlias
open Chains TwoRigid
variable {C S : Type} (P : Spec C S)

theorem alias_nodes : Spec.ruleNodes [aliasRule] = 6 := rfl

theorem bit_nodes (b : Bool) : (bit b).nodes = if b then 5 else 1 := by
  cases b <;> rfl

theorem index_nodes (n : Nat) : (index n).nodes = 2*n + 5 := by
  rw [index,RigidCode.digit_nodes]
  omega

variable [DecidableEq C]

theorem gate_nodes (c : C) (x y : Bool) :
    (gate P c x y).nodes =
      2 * P.machine.constants.number c + 7 + (bit x).nodes + (bit y).nodes := by
  rw [gate,Data.nodes,index_nodes,Data.nodes]
  omega

theorem gate_bound (c : C) (x y : Bool) :
    (gate P c x y).nodes ≤ RigidCode.factor P.symbols := by
  have h := P.machine.constants.number_lt c
  rw [gate_nodes,bit_nodes,bit_nodes,RigidCode.factor,P.length_symbols]
  split <;> split <;> omega

variable [DecidableEq S]

theorem atom_bound (s : Symbol C S) : (atom P s).nodes ≤ RigidCode.factor P.symbols := by
  have plain (u : Symbol C S) :
      (Data.fork (index (P.symbols.number u)) a).nodes ≤ RigidCode.factor P.symbols := by
    have := P.symbols.number_lt u
    rw [Data.nodes,index_nodes,a,Data.nodes,RigidCode.factor]
    omega
  cases s with
  | test i c =>
    cases i
    · exact gate_bound P c false false
    · exact plain (.test true c)
  | emit b c => exact gate_bound P c true b
  | _ => apply plain

theorem code_nodes (t : Raw C S) :
    (code P t).nodes ≤ RigidCode.factor P.symbols * t.nodes := by
  induction t with
  | leaf s => rw [code,Data.nodes,Nat.mul_one]; exact atom_bound P s
  | fork l r ih jh =>
    rw [code,Data.nodes,Data.nodes,Nat.mul_add,Nat.mul_one,Nat.mul_add]
    have : 5 ≤ RigidCode.factor P.symbols := by unfold RigidCode.factor; omega
    omega

theorem ground_bound (es : List (Hyp (Symbol C S))) :
    Spec.ruleNodes (es.map fun e => (code P e.1,code P e.2)) ≤
      RigidCode.factor P.symbols * Spec.ruleNodes es := by
  induction es with
  | nil => simp [Spec.ruleNodes]
  | cons e es ih =>
    rw [List.map_cons,Spec.ruleNodes_cons,Spec.ruleNodes_cons,Nat.mul_add,Nat.mul_add]
    exact Nat.add_le_add (Nat.add_le_add (code_nodes P _) (code_nodes P _)) ih

theorem left_count : (table P false).length = 1 := rfl

theorem right_count :
    (table P true).length = 3 * P.machine.constants.items.length +
      P.machine.states.items.length ^ 2 := by
  rw [table,List.length_map,TwoVars.ShortLean.right_length]

end JCA.FixedAlias

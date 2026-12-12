import JCA.TwoVars.ShortClasses
import JCA.TwoVars.RuleShort
import JCA.TwoVars.ShortLean

namespace JCA.TwoVars.ShortLean
open Chains TwoRigid
variable {C S : Type} (P : Spec C S) (x : Data C)

private theorem block (xs : List C) :
    let a := xs.flatMap fun c =>
      [(port (S := S) false c,test c),(port true c,test c)]
    let b := xs.flatMap fun c =>
      [(test c,state (C := C) (P.machine.leaf c)),
       (port false c,dst false (P.view false c)),(port true c,dst false (P.view true c))]
    Spec.ruleNodes a = 4 * xs.length ∧
    Spec.ruleNodes b = 4 * xs.length +
      (xs.map fun c => (P.view false c).nodes).sum +
      (xs.map fun c => (P.view true c).nodes).sum := by
  induction xs with
  | nil => simp [Spec.ruleNodes]
  | cons c xs ih =>
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.length_cons,
      Spec.ruleNodes_cons,List.map_cons,List.sum_cons] at *
    simp only [port,test,state,dst,Spec.nodes_inject,Data.nodes] at *
    omega

private theorem rows (xs : List S) :
    let a := xs.flatMap fun s => P.machine.states.items.map fun t =>
      (Data.fork (state (C := C) s) (state t),state (P.machine.fork s t))
    Spec.ruleNodes a = 4 * (xs.length * P.machine.states.items.length) := by
  have row (s : S) (ys : List S) :
      Spec.ruleNodes (ys.map fun t => (Data.fork (state (C := C) s) (state t),
        state (P.machine.fork s t))) = 4 * ys.length := by
    induction ys with
    | nil => simp [Spec.ruleNodes]
    | cons t ys ih =>
      rw [List.map_cons,Spec.ruleNodes_cons,ih]
      simp [state,Data.nodes]; omega
  induction xs with
  | nil => simp [Spec.ruleNodes]
  | cons s xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_map,Spec.ruleNodes_append,
      row,List.length_cons,Nat.succ_mul] at *
    omega

theorem ground_nodes :
    Spec.ruleNodes (rules P false ++ rules P true) =
      8 * P.machine.constants.items.length + P.viewNodes false + P.viewNodes true +
      4 * P.machine.states.items.length ^ 2 := by
  have b := block P P.machine.constants.items
  have t := rows P P.machine.states.items
  have a : Spec.ruleNodes (aliases P) = 4 * P.machine.constants.items.length := b.1
  have l : Spec.ruleNodes (leaves P) = 4 * P.machine.constants.items.length +
      P.viewNodes false + P.viewNodes true := b.2
  have e : Spec.ruleNodes (transitions P) =
      4 * (P.machine.states.items.length * P.machine.states.items.length) := t
  change Spec.ruleNodes (aliases P ++ (leaves P ++ transitions P)) = _
  rw [Spec.ruleNodes_append,Spec.ruleNodes_append,a,l,e,Nat.pow_two]
  omega

theorem written_size :
    (system P x).writtenSize = 18 + x.nodes + 24 * P.machine.constants.items.length +
      2 * P.machine.states.items.length + 5 * P.machine.states.items.length ^ 2 +
      P.viewNodes false + P.viewNodes true := by
  let R := system P x
  have g : R.goalsWritten = [R.lhs false,R.rhs false,R.lhs true,R.rhs true] := rfl
  have r : R.rulesWritten = rules P false ++ rules P true := by
    change rules P false ++ (rules P true ++ []) = _
    rw [List.append_nil]
  have l (i : Bool) : (R.lhs i).nodes = 1 := rfl
  have a : (R.rhs false).nodes = 3 := rfl
  have b : (R.rhs true).nodes = 4 + x.nodes := Short.rhs_true_nodes P x
  change (R.goalsWritten.flatMap subterms).length + Spec.ruleNodes R.rulesWritten +
    2 + P.symbols.items.length + 2 + R.rulesWritten.length = _
  rw [g,r,ground_nodes,List.length_append,left_length,right_length,P.length_symbols]
  simp only [List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_nil,
    Spec.nodes_subterms,l,a,b]
  omega

theorem savings :
    (system P x).writtenSize + 20 + 36 * P.machine.constants.items.length +
      5 * P.machine.states.items.length ^ 2 = (Short.system P x).writtenSize := by
  have h := Short.written_size P x
  rw [TwoVars.written_size] at h
  rw [written_size]
  omega

end JCA.TwoVars.ShortLean

import JCA.TwoVars.Rules
import JCA.TwoRigid.RuleSize

/- The additional hypotheses affect the second reading only. Each
   collapse adds two written leaves and one equation to the measure. -/
namespace JCA.TwoVars
open Chains TwoRigid
variable {C S X : Type} (P : Spec C S)

private theorem collapse_size (cs : List C) :
    Spec.ruleNodes (cs.map (collapse (S := S))) = 2 * cs.length := by
  induction cs with
  | nil => simp [Spec.ruleNodes]
  | cons c cs ih =>
    rw [List.map_cons,Spec.ruleNodes_cons,ih]
    simp only [collapse,Data.nodes,List.length_cons]
    omega

theorem rules_count :
    (rules P false ++ rules P true).length = 17 * P.machine.constants.items.length + 4 +
      2 * P.machine.states.items.length ^ 2 := by
  rw [List.length_append,length_rules_left,length_rules_right]
  omega

theorem ground_nodes :
    Spec.ruleNodes (rules P false ++ rules P true) =
      32 * P.machine.constants.items.length + 16 + P.viewNodes false + P.viewNodes true +
      8 * P.machine.states.items.length ^ 2 := by
  change Spec.ruleNodes (P.rules false ++
    (P.rules true ++ P.machine.constants.items.map collapse)) = _
  rw [Spec.ruleNodes_append,Spec.ruleNodes_append,P.ruleNodes_left,P.ruleNodes_right,
    collapse_size]
  omega

theorem written_for (R : Chains.System Bool (Symbol C S) X)
    (goals : R.goals.items = [false,true]) (constants : R.constants = P.symbols)
    (vars : R.variables.items.length = 2) (hyp : R.rules = rules P) :
    R.writtenSize =
      29 + (R.lhs false).nodes + (R.rhs false).nodes + (R.lhs true).nodes +
      (R.rhs true).nodes + 60 * P.machine.constants.items.length +
      2 * P.machine.states.items.length + 10 * P.machine.states.items.length ^ 2 +
      P.viewNodes false + P.viewNodes true := by
  have g : R.goalsWritten = [R.lhs false,R.rhs false,R.lhs true,R.rhs true] := by
    rw [Chains.System.goalsWritten,goals]; rfl
  have r : R.rulesWritten = rules P false ++ rules P true := by
    rw [Chains.System.rulesWritten,goals,hyp]
    simp
  change (R.goalsWritten.flatMap subterms).length + Spec.ruleNodes R.rulesWritten +
    R.goals.items.length + R.constants.items.length + R.variables.items.length +
    R.rulesWritten.length = _
  rw [g,r,ground_nodes,rules_count,goals,vars,constants,P.length_symbols]
  simp only [List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_nil,
    List.length_cons,Spec.nodes_subterms]
  omega

end JCA.TwoVars

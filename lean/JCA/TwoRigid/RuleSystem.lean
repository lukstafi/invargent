import JCA.TwoRigid.RuleSize
import JCA.TwoRigid.Reduction

/- A fully written instance has two equations and eight variables.
   The input occurs just once, in the right side of the second equation. -/
namespace JCA.TwoRigid.Spec
open Chains
variable {C S X : Type} (P : Spec C S) (x : Data C)

private theorem nodes_literal (t : Data C) :
    (TreeTest.literal (X := X) t).nodes = t.nodes := by
  induction t <;> simp_all [TreeTest.literal,Data.nodes]

theorem goals_count : (P.system x).goals.items.length = 2 := rfl

theorem variables_count : (P.system x).variables.items.length = 8 := rfl

theorem lhs_nodes (side : Bool) : ((P.system x).lhs side).nodes = 33 := rfl

theorem rhs_false_nodes : ((P.system x).rhs false).nodes = 33 := rfl

theorem rhs_true_nodes : ((P.system x).rhs true).nodes = 38 + x.nodes := by
  simp [system,names,pack,rhs,var,Data.nodes,nodes_literal,dst,nodes_inject]
  omega

theorem goals_nodes :
    ((P.system x).goalsWritten.flatMap subterms).length = 137 + x.nodes := by
  have eq : (P.system x).goalsWritten = [(P.system x).lhs false,(P.system x).rhs false,
      (P.system x).lhs true,(P.system x).rhs true] := rfl
  simp [eq,nodes_subterms,P.lhs_nodes,P.rhs_false_nodes,P.rhs_true_nodes]
  omega

theorem rules_written : (P.system x).rulesWritten = P.rules false ++ P.rules true := by
  change P.rules false ++ (P.rules true ++ []) = _
  rw [List.append_nil]

theorem rules_count :
    (P.system x).rulesWritten.length = 16 * P.machine.constants.items.length + 4 +
      2 * P.machine.states.items.length ^ 2 := by
  rw [P.rules_written,List.length_append,P.length_rules_left,P.length_rules_right]
  omega

theorem ground_nodes :
    ((P.system x).sidesWritten.flatMap subterms).length =
      30 * P.machine.constants.items.length + 16 + P.viewNodes false + P.viewNodes true +
      8 * P.machine.states.items.length ^ 2 := by
  change ruleNodes (P.system x).rulesWritten = _
  rw [P.rules_written,ruleNodes_append,P.ruleNodes_left,P.ruleNodes_right]
  omega

/-- Exact written size, counting names, hypotheses and all term nodes.
    The two view sizes each include one tree per enumerated constant. -/
theorem written_size :
    (P.system x).writtenSize = 172 + x.nodes +
      57 * P.machine.constants.items.length + 2 * P.machine.states.items.length +
      10 * P.machine.states.items.length ^ 2 + P.viewNodes false + P.viewNodes true := by
  have constants : (P.system x).constants = P.symbols := rfl
  rw [Chains.System.writtenSize,P.goals_nodes,P.ground_nodes,P.goals_count,
    P.variables_count,P.rules_count,constants,P.length_symbols]
  omega

end JCA.TwoRigid.Spec

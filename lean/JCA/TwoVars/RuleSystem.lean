import JCA.TwoVars.RuleSize
import JCA.TwoVars.System

namespace JCA.TwoVars
open Chains TwoRigid
variable {C S X : Type} (P : Spec C S) (x : Data C)

private theorem literal_nodes (t : Data C) :
    (TreeTest.literal (X := X) t).nodes = t.nodes := by
  induction t <;> simp_all [TreeTest.literal,Data.nodes]

theorem goals_count : (system P x).goals.items.length = 2 := rfl
theorem variables_count : (system P x).variables.items.length = 2 := rfl

theorem lhs_nodes (side : Bool) : ((system P x).lhs side).nodes = 1 := rfl
theorem rhs_false_nodes : ((system P x).rhs false).nodes = 21 := rfl

theorem rhs_true_nodes : ((system P x).rhs true).nodes = 22 + x.nodes := by
  simp [system,right,expr,a,Data.nodes,literal_nodes,dst,Spec.nodes_inject]
  omega

/-- The four open terms contribute exactly 45 nodes plus a single
    occurrence of the input tree. The remaining terms are ground. -/
theorem written_size : (system P x).writtenSize =
    74 + x.nodes + 60 * P.machine.constants.items.length +
    2 * P.machine.states.items.length + 10 * P.machine.states.items.length ^ 2 +
    P.viewNodes false + P.viewNodes true := by
  rw [written_for P _ rfl rfl rfl rfl,lhs_nodes,rhs_false_nodes,lhs_nodes,rhs_true_nodes]
  omega

end JCA.TwoVars

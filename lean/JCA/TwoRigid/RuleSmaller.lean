import JCA.TwoRigid.RuleSystem
import JCA.TwoRigid.FiveFour

/- The three systems have identical alphabets and identical lists
   of hypotheses. Their goal trees and variable counts differ. -/
namespace JCA.TwoRigid
open Chains
variable {C S X : Type} (P : Spec C S) (x : Data C)

private theorem literal_size (t : Data C) :
    (TreeTest.literal (X := X) t).nodes = t.nodes := by
  induction t <;> simp_all [TreeTest.literal,Data.nodes]

namespace Five

theorem compile_size (xs : Binary.Cover X) (r : Bool → X → Expression C S X) :
    (compile P xs r).writtenSize =
      27 + xs.items.length + 2 * (pack (S := S) (C := C) var xs.items).nodes +
      (pack (r false) xs.items).nodes + (pack (r true) xs.items).nodes +
      57 * P.machine.constants.items.length + 2 * P.machine.states.items.length +
      10 * P.machine.states.items.length ^ 2 + P.viewNodes false + P.viewNodes true := by
  let R := compile P xs r
  have goals : R.goalsWritten = [pack var xs.items,pack (r false) xs.items,
      pack var xs.items,pack (r true) xs.items] := rfl
  have rules : R.rulesWritten = P.rules false ++ P.rules true := by
    change P.rules false ++ (P.rules true ++ []) = _
    rw [List.append_nil]
  change (R.goalsWritten.flatMap subterms).length + Spec.ruleNodes R.rulesWritten +
      2 + P.symbols.items.length + xs.items.length + R.rulesWritten.length = _
  rw [goals,rules,Spec.ruleNodes_append,P.ruleNodes_left,P.ruleNodes_right,
    P.length_symbols,List.length_append,P.length_rules_left,P.length_rules_right]
  simp only [List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_nil,
    Spec.nodes_subterms]
  omega

theorem lhs_nodes (side : Bool) : ((system P x).lhs side).nodes = 21 := rfl
theorem rhs_false_nodes : ((system P x).rhs false).nodes = 21 := rfl

theorem rhs_true_nodes : ((system P x).rhs true).nodes = 26 + x.nodes := by
  simp [system,compile,names,pack,rhs,frame,var,Data.nodes,literal_size,dst,Spec.nodes_inject]
  omega

theorem written_size : (system P x).writtenSize + 51 = (P.system x).writtenSize := by
  rw [Spec.written_size,system,compile_size]
  have a : names.items.length = 5 := rfl
  have b : (pack (C := C) (S := S) var names.items).nodes = 21 := rfl
  have c : (pack (rhs P x false) names.items).nodes = 21 := rfl
  have d : (pack (rhs P x true) names.items).nodes = 26 + x.nodes := rhs_true_nodes P x
  rw [a,b,c,d]
  omega

end Five

namespace Four

theorem lhs_nodes (side : Bool) : ((system P x).lhs side).nodes = 17 := rfl
theorem rhs_false_nodes : ((system P x).rhs false).nodes = 19 := rfl

theorem rhs_true_nodes : ((system P x).rhs true).nodes = 24 + x.nodes := by
  simp [system,Five.compile,names,pack,rhs,Five.frame,Five.var,Data.nodes,literal_size,
    dst,Spec.nodes_inject]
  omega

theorem written_size : (system P x).writtenSize + 64 = (P.system x).writtenSize := by
  rw [Spec.written_size,system,Five.compile_size]
  have a : names.items.length = 4 := rfl
  have b : (pack (C := C) (S := S) Five.var names.items).nodes = 17 := rfl
  have c : (pack (rhs P x false) names.items).nodes = 19 := rfl
  have d : (pack (rhs P x true) names.items).nodes = 24 + x.nodes := rhs_true_nodes P x
  rw [a,b,c,d]
  omega

end Four
end JCA.TwoRigid

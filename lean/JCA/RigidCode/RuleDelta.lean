import JCA.RigidCode.RuleBound

/- Isolate the cost of the varying subtree in the guarded reduction.
   The surrounding code, including every hypothesis, is fixed. -/
namespace JCA.RigidCode
open Chains TwoRigid
variable {C S : Type} [DecidableEq C] [DecidableEq S]
    (cs : Binary.Cover (Symbol C S))

def payload (x : Data C) :=
  (term (X := Bool) cs (TreeTest.literal (dst false x))).nodes

theorem payload_leaf (c : C) :
    payload cs (.leaf c) = 2 * cs.number (.output false c) + 7 :=
  mark_nodes (Sum.inl (β := Bool) ()) _

theorem payload_fork (l r : Data C) :
    payload cs (.fork l r) = payload cs l + payload cs r + 5 :=
  cell_nodes _ _ _

variable (P : Spec C S) (x y : Data C) (n : Nat)

private theorem rhs_delta (h : payload P.symbols x = payload P.symbols y + n) :
    ((compile (TwoVars.system P x)).rhs true).nodes =
      ((compile (TwoVars.system P y)).rhs true).nodes + n := by
  change (term P.symbols (TwoVars.expr (TwoVars.right P x))).nodes =
    (term P.symbols (TwoVars.expr (TwoVars.right P y))).nodes + n
  simp only [TwoVars.right,TwoVars.expr,term,cell_nodes]
  unfold payload at h
  omega

private theorem two_cost (R : Instance) (g : R.goals.items = [false,true]) :
    R.writtenSize = (R.rhs true).nodes +
      ((R.lhs false).nodes + (R.rhs false).nodes + (R.lhs true).nodes +
      (R.sidesWritten.flatMap subterms).length + R.goals.items.length +
      R.constants.items.length + R.variables.items.length + R.rulesWritten.length) := by
  rw [System.writtenSize,System.goalsWritten,g]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,
    List.nil_append,List.length_append,List.length_nil,subterms_nodes]
  omega

theorem system_delta (h : payload P.symbols x = payload P.symbols y + n) :
    (compile (TwoVars.system P x)).writtenSize =
      (compile (TwoVars.system P y)).writtenSize + n := by
  rw [two_cost _ rfl,two_cost (compile (TwoVars.system P y)) rfl,rhs_delta P x y n h]
  exact Nat.add_right_comm _ _ _

end JCA.RigidCode

import JCA.TinyRigid.Machine
import JCA.RigidCode.RuleInput
import JCA.TwoVars.RuleShort

namespace JCA.TinyRigid
open Chains TwoRigid
variable {C X : Type} (cs : Binary.Cover C) [DecidableEq C]

def factor := 2 * cs.items.length + 3

theorem leaf_nodes (c : C) :
    (code cs (.leaf c)).nodes = 2 * cs.number c + 5 := by
  rw [code,Data.nodes,RigidCode.digit_nodes,Data.nodes]
  omega

theorem code_nodes (t : Data C) : (code cs t).nodes ≤ factor cs * t.nodes := by
  induction t with
  | leaf c =>
    have := cs.number_lt c
    rw [leaf_nodes,Data.nodes,Nat.mul_one,factor]
    omega
  | fork l r ih jh =>
    rw [code,Data.nodes,Data.nodes,Nat.mul_add,Nat.mul_one,Nat.mul_add]
    have : 3 ≤ factor cs := by unfold factor; omega
    omega

/-- Save two nodes at a constant and four at each fork relative
    to the general one-constant compiler. -/
theorem code_saving (t : Data C) :
    (code cs t).nodes + 3*t.nodes = (RigidCode.code cs t).nodes + 1 := by
  induction t with
  | leaf c =>
    rw [leaf_nodes,Data.nodes,RigidCode.code,RigidCode.mark_nodes]
  | fork l r ih jh =>
    rw [code,Data.nodes,Data.nodes,RigidCode.code,RigidCode.cell_nodes]
    omega

private theorem ground_bound (es : List (Hyp C)) :
    Spec.ruleNodes (rules cs es) ≤ factor cs * Spec.ruleNodes es := by
  induction es with
  | nil => simp [rules,Spec.ruleNodes]
  | cons e es ih =>
    change Spec.ruleNodes ((code cs e.1,code cs e.2) :: rules cs es) ≤ _
    rw [Spec.ruleNodes_cons,Spec.ruleNodes_cons,Nat.mul_add,Nat.mul_add]
    exact Nat.add_le_add (Nat.add_le_add (code_nodes cs _) (code_nodes cs _)) ih

omit [DecidableEq C] in
private theorem literal_nodes (t : Data C) :
    (TreeTest.literal (X := X) t).nodes = t.nodes := by
  induction t <;> simp_all [TreeTest.literal,Data.nodes]

omit [DecidableEq C] in
theorem system_size (a : C) (H : Bool → List (Hyp C)) (c w : Data C) :
    (system cs a H c w).writtenSize =
      12 + cs.items.length + c.nodes + w.nodes + Spec.ruleNodes (H false ++ H true) +
      (H false ++ H true).length := by
  let R := system cs a H c w
  have eq : R.rulesWritten = H false ++ H true := by
    change H false ++ (H true ++ []) = _
    rw [List.append_nil]
  change (R.goalsWritten.flatMap subterms).length + Spec.ruleNodes R.rulesWritten +
    2 + cs.items.length + 2 + R.rulesWritten.length = _
  rw [eq]
  simp [R,system,System.goalsWritten,Counter.pair,Xv,Yv,Spec.nodes_subterms,
    Data.nodes,literal_nodes]
  omega

theorem system_bound (a : C) (H : Bool → List (Hyp C)) (c w : Data C) :
    (system ⟨[()],fun _ => .head _⟩ () (rules cs ∘ H) (code cs c) (code cs w)).writtenSize ≤
    factor cs * (system cs a H c w).writtenSize := by
  rw [system_size,system_size]
  have hs : 3 ≤ factor cs := by unfold factor; omega
  have count := Nat.mul_le_mul_right (H false ++ H true).length
    (show 1 ≤ factor cs by omega)
  rw [Nat.one_mul] at count
  have hg := ground_bound cs (H false ++ H true)
  have hc := code_nodes cs c
  have hw := code_nodes cs w
  have eq : (rules cs ∘ H) false ++ (rules cs ∘ H) true = rules cs (H false ++ H true) := by
    simp [rules]
  rw [eq,show (rules cs (H false ++ H true)).length = (H false ++ H true).length from
    List.length_map _,List.length_cons,List.length_nil]
  simp only [Nat.mul_add]
  omega

end JCA.TinyRigid

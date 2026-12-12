import JCA.FixedAlias.RuleSize

namespace JCA.FixedAlias
open Chains TwoRigid TwoVars.ShortLean
variable {C S : Type} [DecidableEq C] [DecidableEq S] (P : Spec C S)

/-- A single fixed hypothesis contributes six nodes and one list
    entry. The four goal sides contribute eight nodes in addition to
    the coded header and input. The five names bring the total to 20. -/
theorem system_size (h w : Raw C S) :
    (TinyRigid.system ⟨[()],fun _ => .head _⟩ () (table P) (code P h) (code P w)).writtenSize =
      20 + (code P h).nodes + (code P w).nodes + Spec.ruleNodes (table P true) +
      (rules P true).length := by
  rw [TinyRigid.system_size,Spec.ruleNodes_append,List.length_append,left_count,
    List.length_cons,List.length_nil]
  have fixed : Spec.ruleNodes (table P false) = 6 := alias_nodes
  have same : (table P true).length = (rules P true).length := List.length_map _
  rw [fixed,same]
  omega

/-- The general one-constant expansion factor suffices even after
    replacing all aliases by one fixed equation. -/
theorem system_bound (h w : Raw C S) :
    (TinyRigid.system ⟨[()],fun _ => .head _⟩ () (table P) (code P h) (code P w)).writtenSize ≤
      RigidCode.factor P.symbols *
        (TinyRigid.system P.symbols .guard (rules P) h w).writtenSize := by
  let k := RigidCode.factor P.symbols
  have hk : 5 ≤ k := by unfold k RigidCode.factor; omega
  have head : 20 ≤ k * (12 + P.symbols.items.length) := by
    rw [Nat.mul_add]
    omega
  have fixed : Spec.ruleNodes (table P true) ≤
      k * Spec.ruleNodes (rules P false ++ rules P true) := by
    rw [Spec.ruleNodes_append,Nat.mul_add]
    exact Nat.le_trans (ground_bound P _) (Nat.le_add_left _ _)
  have len : (rules P true).length ≤ k * (rules P false ++ rules P true).length := by
    have hi := Nat.mul_le_mul_right (rules P false ++ rules P true).length
      (show 1 ≤ k by omega)
    rw [Nat.one_mul,List.length_append] at hi
    rw [List.length_append]
    omega
  rw [system_size,TinyRigid.system_size,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_add]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add head (code_nodes P h)) (code_nodes P w)) fixed) len

end JCA.FixedAlias

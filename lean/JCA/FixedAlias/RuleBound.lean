import JCA.FixedAlias.RuleSystem
import JCA.FixedAlias.RuleInput

namespace JCA.FixedAlias
open Chains Turing TwoRigid
variable {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : Machine Q A) (qs : Binary.Cover Q) (as : Binary.Cover A)

theorem input_bound (w : List A) :
    (input M qs as w).nodes ≤ RigidCode.expansion qs.items.length as.items.length *
      (5 + 2*w.length) := by
  rw [← TinyRigid.raw_nodes M qs as w]
  exact Nat.le_trans (code_nodes _ _)
    (Nat.mul_le_mul_right _ (RigidCode.factor_bound M qs as w))

theorem target_size (w : List A) :
    (target M qs as w).writtenSize ≤ RigidCode.factor (TinyRigid.P M qs as).symbols *
      (TwoVars.ShortLean.instanceOf M qs as w).writtenSize :=
  system_bound (TinyRigid.P M qs as) (TinyRigid.accept M qs as) (TinyRigid.raw M qs as w)

/-- The same polynomial as for RigidCode and TinyRigid covers the
    construction with a single machine-independent left hypothesis. -/
theorem target_bound (w : List A) :
    (target M qs as w).writtenSize ≤ RigidCode.bound qs.items.length as.items.length w.length := by
  have hi := TinyRigid.lean_bound M qs as w
  exact Nat.le_trans (target_size M qs as w)
    (Nat.mul_le_mul (RigidCode.factor_bound M qs as w) (by omega))

theorem fixed_input_bound (w : List A) :
    (target M qs as w).writtenSize ≤
      RigidCode.bound qs.items.length as.items.length 0 +
      (2 * RigidCode.expansion qs.items.length as.items.length) * w.length := by
  rw [← RigidCode.affine]
  exact target_bound M qs as w

end JCA.FixedAlias

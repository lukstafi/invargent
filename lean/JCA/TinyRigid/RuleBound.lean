import JCA.TinyRigid.RuleInput
import JCA.TwoVars.RuleLean

namespace JCA.TinyRigid
open Chains Turing TwoRigid
variable {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : Machine Q A) (qs : Binary.Cover Q) (as : Binary.Cover A)

omit [DecidableEq Q] in
theorem factor_bound :
    factor (P M qs as).symbols + 2 ≤ RigidCode.expansion qs.items.length as.items.length :=
  RigidCode.factor_bound M qs as []

theorem question_size (w : List A) :
    (question M qs as w).writtenSize ≤ factor (P M qs as).symbols *
      (TwoVars.Short.instanceOf M qs as w).writtenSize :=
  system_bound (P M qs as).symbols .guard (TwoVars.rules (P M qs as))
    (accept M qs as) (raw M qs as w)

theorem target_size (w : List A) :
    (target M qs as w).writtenSize ≤ factor (P M qs as).symbols *
      (TwoVars.ShortLean.instanceOf M qs as w).writtenSize :=
  system_bound (P M qs as).symbols .guard (TwoVars.ShortLean.rules (P M qs as))
    (accept M qs as) (raw M qs as w)

omit [DecidableEq Q] in
theorem lean_bound (w : List A) :
    (TwoVars.ShortLean.instanceOf M qs as w).writtenSize + 56 ≤
      TwoVars.bound qs.items.length as.items.length w.length := by
  have h := TwoVars.Short.instance_bound M qs as w
  have eq := TwoVars.ShortLean.savings (P M qs as)
    (TwoVars.paint (compile M qs as) 0 (StackLog.record (compile M qs as) (start M w)))
  change (TwoVars.ShortLean.instanceOf M qs as w).writtenSize + 20 + _ + _ =
    (TwoVars.Short.instanceOf M qs as w).writtenSize at eq
  omega

/-- The same polynomial upper bound as for the general one-constant
    compiler applies to the smaller set of hypotheses. -/
theorem target_bound (w : List A) :
    (target M qs as w).writtenSize ≤
      RigidCode.bound qs.items.length as.items.length w.length := by
  have f := factor_bound M qs as
  have l := lean_bound M qs as w
  exact Nat.le_trans (target_size M qs as w) (Nat.mul_le_mul (by omega) (by omega))

theorem question_bound (w : List A) :
    (question M qs as w).writtenSize ≤
      RigidCode.bound qs.items.length as.items.length w.length := by
  have f := factor_bound M qs as
  have l := TwoVars.Short.instance_bound M qs as w
  exact Nat.le_trans (question_size M qs as w) (Nat.mul_le_mul (by omega) (by omega))

end JCA.TinyRigid

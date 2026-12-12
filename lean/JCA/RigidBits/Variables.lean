import JCA.RigidBits.Bound

namespace JCA.RigidBits
open Chains
variable {C X : Type}

def occurrences : Term C X → Nat
  | .leaf (.inl _) => 0
  | .leaf (.inr _) => 1
  | .fork p q => occurrences p + occurrences q

theorem twice_extra (t : Term Unit Bool) :
    2 * extra t = nodes t + 1 + 2 * occurrences t := by
  induction t with
  | leaf c => cases c <;> rfl
  | fork p q i j => rw [extra,nodes,occurrences]; omega

theorem literal_occurrences (t : Data C) :
    occurrences (X := X) (TreeTest.literal t) = 0 := by
  induction t <;> simp_all [TreeTest.literal,occurrences]

theorem digit_occurrences (k : Nat) :
    occurrences (X := X) (RigidCode.digit (.inl ()) k) = 0 := by
  induction k <;> simp_all [RigidCode.digit,occurrences]

theorem compiled_occurrences [DecidableEq C] (cs : Binary.Cover C) (t : Term C X) :
    occurrences (RigidCode.term cs t) = occurrences t := by
  induction t with
  | leaf c => cases c <;> simp [RigidCode.term,RigidCode.mark,occurrences,digit_occurrences]
  | fork p q i j =>
    simp [RigidCode.term,RigidCode.cell,occurrences,digit_occurrences,i,j]

variable {S : Type} [DecidableEq C] [DecidableEq S]

/-- Each target equation has a single output variable on the left and
    three occurrences of the input variable on the right. -/
theorem rhs_occurrences (P : TwoRigid.Spec C S) (x : Data C) (b : Bool) :
    occurrences ((RigidCode.compile (TwoVars.system P x)).rhs b) = 3 := by
  change occurrences (RigidCode.term _ ((TwoVars.system P x).rhs b)) = _
  rw [compiled_occurrences]
  cases b
  · rfl
  · change occurrences (TwoVars.expr (TwoVars.right P x)) = 3
    simp [TwoVars.expr,TwoVars.right,TwoVars.a,occurrences,literal_occurrences]

theorem question_occurrences {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (T : Turing.Machine Q A) (qs : Binary.Cover Q) (as : Binary.Cover A)
    (w : List A) (b : Bool) :
    occurrences ((RigidCode.question T qs as w).rhs b) = 3 :=
  rhs_occurrences _ _ b

end JCA.RigidBits

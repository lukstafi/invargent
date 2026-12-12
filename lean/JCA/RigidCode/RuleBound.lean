import JCA.RigidCode.RuleSize
import JCA.RigidCode.Halting
import JCA.TwoVars.RuleTuring

/- Apply the one-constant bound to the two-variable halting instances.
   The alphabet depends on the machine and its covers alone. -/
namespace JCA.RigidCode
open Turing

/-- q states, a alphabet entries and d defined transitions, counting
    multiplicities in the two covers. -/
def alphabetSize (q a d : Nat) :=
  let p := 3 + q * (2 + a * 2)
  let m := 2 * (a + 1) + q * (3 * a + 2) + d
  let c := 3 * ((5 + p + 3*a + m) + 1)
  let s := 4 + 3 * (7 + 3*a + 2*m)
  5 + 11*c + 2*s

def expansion (q a : Nat) := 2 * alphabetSize q a (q*a) + 5

def bound (q a n : Nat) := expansion q a * TwoVars.bound q a n

theorem affine (q a n : Nat) :
    bound q a n = bound q a 0 + (2 * expansion q a) * n := by
  have eq : TwoVars.bound q a n = TwoVars.bound q a 0 + 2 * n := by
    simp only [TwoVars.bound,TwoVars.size,TwoVars.stackSize]
    omega
  rw [bound,bound,eq,Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm _ 2]

variable {Q A : Type} [DecidableEq A] (M : Machine Q A)
    (qs : Binary.Cover Q) (as : Binary.Cover A)

theorem constants_count (w : List A) :
    (TwoVars.instanceOf M qs as w).constants.items.length =
      alphabetSize qs.items.length as.items.length (entries M as qs.items) := by
  let m := Turing.compile M qs as
  let p := states qs as
  change (TwoVars.spec m goal p as).symbols.items.length = _
  rw [TwoRigid.Spec.length_symbols]
  change 5 + 11 * (TwoVars.inks m p as).items.length + 2 * (TwoVars.tags m as).items.length = _
  rw [TwoVars.ink_count,TwoVars.tag_count,StackLog.tokens_length,StackLog.states_length]
  unfold m p
  rw [states_length,edges_length]
  rfl

theorem factor_bound (w : List A) :
    factor (TwoVars.instanceOf M qs as w).constants ≤ expansion qs.items.length as.items.length := by
  rw [factor,constants_count,expansion]
  have := entries_bound M as qs.items
  simp only [alphabetSize]
  omega

variable [DecidableEq Q]

/-- A polynomial bound in the two enumeration lengths and the word
    length. For fixed covers the bound is affine in the word length. -/
theorem question_bound (w : List A) :
    (question M qs as w).writtenSize ≤ bound qs.items.length as.items.length w.length :=
  Nat.le_trans (written_bound _) (Nat.mul_le_mul (factor_bound M qs as w)
    (TwoVars.instance_bound M qs as w))

theorem fixed_input_bound (w : List A) :
    (question M qs as w).writtenSize ≤
      bound qs.items.length as.items.length 0 +
      (2 * expansion qs.items.length as.items.length) * w.length := by
  rw [← affine]
  exact question_bound M qs as w

end JCA.RigidCode

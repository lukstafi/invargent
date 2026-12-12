import JCA.BitRun.Single
import JCA.BitRun.Verifier

namespace JCA.BitRun
open Words Monadic

def verifyBudget (l : Nat) := total l + 37*(limit l + 1)

theorem verify_degree (l : Nat) : verifyBudget l ≤ verifyBudget 1 * (l+1)^10 := by
  rw [verifyBudget,verifyBudget,Nat.add_mul,Nat.mul_assoc 37]
  refine Nat.add_le_add (total_degree l) (Nat.mul_le_mul_left _ ?_)
  exact Nat.le_trans (limit_degree l)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos l) (by decide)))

variable {S I : Type} {rank : S → Nat} {n : Nat} [DecidableEq S] [DecidableEq I]
    [Subsingleton (Letter rank)]
    (U : Fin n → Prop) [DecidablePred U] (mono : Mono rank)
    (alphabet : List S) (is : List I) (D C : I → Constraint rank (Fin n))

def verifyRun (bs : List Bool) :
    DAG.Run (Unary.CNF.check (Direct.sat U mono alphabet is D C) bs)
      (verifyBudget (Direct.size alphabet is D C)) :=
  (run U mono alphabet is D C).bind
    (n := 37*(limit (Direct.size alphabet is D C) + 1))
    (fun cs => Unary.CNF.check cs bs)
    fun cs eq => (Check.verify cs bs).weaken (by
      rw [eq,Check.budget]
      have := sat_limit U mono alphabet is D C
      omega)

def verify (bs : List Bool) := record (verifyRun U mono alphabet is D C bs)

theorem verification_work (bs : List Bool) :
    (verify U mono alphabet is D C bs).2 ≤
      verifyBudget 1 * (Direct.size alphabet is D C + 1)^10 :=
  Nat.le_trans (verifyRun U mono alphabet is D C bs).bound (verify_degree _)

theorem verify_eq (bs : List Bool) :
    (verify U mono alphabet is D C bs).1 = Unary.CNF.check (Direct.sat U mono alphabet is D C) bs :=
  (verifyRun U mono alphabet is D C bs).correct

variable (A : Alphabet rank) (all : ∀ s, s ∈ alphabet) (cover : ∀ i, i ∈ is)
include A all cover

/-- A positive verification result suffices for the existing concrete
    answer extractor. The checker does not expand those words itself. -/
theorem sound {bs} (ok : (verify U mono alphabet is D C bs).1) :
    let E := Direct.fromBits U mono alphabet is D C bs
    JCA.Valid U E ∧ Answers D C (projects E) := by
  rw [verify_eq] at ok
  exact Direct.fromBits_ok U mono alphabet is D C A all cover ok

theorem verified :
    HasPrefixAnswer U D C ↔
      ∃ bs, bs.length ≤ 3 * Direct.satBound 1 * (Direct.size alphabet is D C+1)^5 ∧
        (verify U mono alphabet is D C bs).1 := by
  simp only [verify_eq]
  exact Direct.certificate U mono alphabet is D C A all cover

theorem plain_verified :
    HasAnswer D C ↔
      ∃ bs, bs.length ≤ 3 * Direct.satBound 1 * (Direct.size alphabet is D C+1)^5 ∧
        (verify (fun _ => False) mono alphabet is D C bs).1 :=
  (Constants.plain_iff A D C).trans
    (verified (fun _ => False) mono alphabet is D C A all cover)

end JCA.BitRun

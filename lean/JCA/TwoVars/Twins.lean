import JCA.TwoVars.Base
import JCA.TwoRigid.Twins

namespace JCA.TwoVars
open Chains TwoRigid

variable {C S : Type}

theorem check_preimage (q : Raw C S) (i : Bool) (s : S) :
    erase true q = .leaf (.check i s) ↔ q = .leaf (.check i s) := by
  cases q with
  | leaf a => cases a <;> simp [erase,inject,merge]
  | fork => simp [erase,inject]

theorem fixed_plain {q : Raw C S} {i : Bool} (h : Spec.PlainTree false i q) :
    erase true q = q := by
  induction h with
  | output | literal => rfl
  | @node x y _ _ l r =>
    change Data.fork (erase true x) (erase true y) = _
    rw [l,r]

variable (P : Spec C S)

/-- Erasure cannot manufacture a test state. In particular no new
    test witnesses appear when the two output alphabets merge. -/
theorem test_link (x : Raw C S) (i : Bool) (s : S) :
    Linked P x (.leaf (.check i s)) ↔ P.Linked x (.leaf (.check i s)) := by
  unfold Linked Spec.Linked
  apply exists_congr
  intro t
  rw [read_left]
  exact and_congr_right fun _ => check_preimage _ i s

/-- A left reading that collapses to ok(false,i) already forces all
    output leaves on the right to have branch false. -/
theorem plain_link (i : Bool) (y : Raw C S) :
    Linked P (.leaf (.ok false i)) y ↔ P.Linked (.leaf (.ok false i)) y := by
  unfold Linked Spec.Linked
  apply exists_congr
  intro t
  rw [read_left]
  apply and_congr_right
  intro h
  rw [read,fixed_plain (Spec.plain_read t h)]

theorem test_iff (x : Raw C S) (s : S) :
    (∀ i, Linked P x (.leaf (.check i s))) ↔ ∃ t : Data C, x = src t ∧ P.machine.eval t = s := by
  simp only [test_link,P.test_iff]

theorem plain_iff (y : Raw C S) :
    (∀ i, Linked P (.leaf (.ok false i)) y) ↔ ∃ t : Data C, y = dst false t := by
  simp only [plain_link,P.plain_iff]

end JCA.TwoVars

import JCA.TwoVars.RuleList
import JCA.TwoVars.ChoiceFork

namespace JCA.TwoVars
open Chains TwoRigid
variable {C S : Type} (P : Spec C S)

theorem equates_read (side : Bool) {s t : Raw C S}
    (h : Equates (rules P side) s t) : read P side s = read P side t := by
  induction h with
  | refl => rfl
  | hyp e he => exact valid_rules P side e he
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | fork _ _ ih jh => rw [read_fork,read_fork,ih,jh]

/-- The augmented second congruence forgets the output colour and
    retains all distinctions between check markers. -/
theorem equates_iff (side : Bool) (s t : Raw C S) :
    Equates (rules P side) s t ↔ read P side s = read P side t := by
  refine ⟨equates_read P side,fun h => ?_⟩
  exact .trans (normalize P side s) (.symm (h.symm ▸ normalize P side t))

end JCA.TwoVars

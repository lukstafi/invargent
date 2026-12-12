import JCA.RationalCode.Compact.Reduction
import JCA.RationalCode.Compact.Size
import JCA.Chains.Controls

namespace JCA.RationalCode.Compact.Controls
open RationalReplay

def test : Code arity where
  tag := alphabet.number
  inj := alphabet.number_inj
  phase
    | .zero => false
    | .bin b => b
  base := .zero
  nullary := rfl

def unitCover : Binary.Cover Unit := ⟨[()],by simp⟩
def recursive (b : Bool) : Unit → Pin arity Unit := fun _ => ⟨.bin b,fun _ => .hole ()⟩
def echo : Constraint arity (Unit ⊕ Unit) := [⟨.hole (.inr ()),.hole (.inl ())⟩]

/-- Each row pins the slot to a binary node with both children equal
    to x. The answer x = slot produces two different infinite trees. -/
theorem both_recursive :
    Answer [()] (test.pin ∘ recursive false) (test.pin ∘ recursive true)
      (test.equations echo) (test.equations echo) := by
  apply (test.transfer unitCover unitCover (l := recursive false) (u := recursive true)
    (C := echo) (D := echo) (fun _ => Bool.false_ne_true) (fun _ _ _ _ _ _ => rfl)).mpr
  obtain ⟨v,h⟩ := guarded_exists [()] unitCover.complete (recursive false)
  obtain ⟨w,k⟩ := guarded_exists [()] unitCover.complete (recursive true)
  apply converse [()] [()] unitCover.complete unitCover.complete (v := v) (w := w)
  · simpa [Row,echo,Rational.Holds,Rational.eval,ports] using h ()
  · simpa [Row,echo,Rational.Holds,Rational.eval,ports] using k ()
  · intro u
    rw [h u,k u]
    exact GeneratedF.slot u

theorem naked_key_invalid (n : Nat) : ¬ test.Valid (tree.key n) := by
  rintro ⟨p,e⟩
  exact zero_ne_pair (pair_inj e).2.1

open Chains.Controls

theorem rejected : ¬ (target (conflict false)).Yes := by
  rw [reduction_sreu,← (conflict false).binary false]
  exact Chains.Controls.rejected

theorem accepted : (target (conflict true)).Yes := by
  rw [reduction_sreu,← (conflict true).binary false]
  exact Chains.Controls.accepted

end JCA.RationalCode.Compact.Controls

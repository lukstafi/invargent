import JCA.PurePin.Exact

namespace JCA.PurePin
open Pattern Partition LinearExamples
open GroundPin renaming Alphabet → Kit
variable {S H : Type} {rank : S → Nat}

namespace Blocks
open Port
variable {R : Instance} {s : Port R → Nat}

theorem tiny (promise : R.Three) (t : R.Token) : t.pos.val+1 ≤ R.capacity := by
  have := (promise.range t.row).2
  have := t.pos.isLt
  omega

namespace Good
variable (ok : Good s)
include ok

theorem bridges (j : R.Group) : s (left j) = s hub := by
  obtain ⟨l,r⟩ := ok.bridge_inside j
  rcases l with e | ⟨i,eq⟩
  · exact e
  have lo := (window R i).1
  have le := start_lo R j
  have pos := wide R
  rcases r with h | ⟨k,h⟩
  · unfold point at eq
    omega
  · have hi := (window R k).2
    unfold point at eq h
    omega

theorem center_at (promise : R.Three) (i : R.Item) :
    ∃ v, s (center i) = point s v := by
  let t : R.Token := GroundPin.firstToken i
  obtain ⟨left,right⟩ := ok.item_inside t
  rcases left with e | h
  · have small := tiny promise t
    have gap := wide R
    rcases right with eq | ⟨v,eq⟩
    · omega
    · have := (window R v).1
      unfold point at eq
      omega
  · exact h

theorem tip_at (promise : R.Three) {t : R.Token} {v : R.Input}
    (eq : s (center t.row) = point s v) :
    ∃ w : R.Input, w.row = v.row ∧ t.pos.val + 1 + s (center t.row) = point s w := by
  rcases (ok.item_inside t).2 with e | ⟨w,h⟩
  · unfold point at eq
    omega
  refine ⟨w,?_,h⟩
  have := tiny promise t
  unfold point at h eq
  apply same_row R <;> omega

end Good
end Blocks

end JCA.PurePin

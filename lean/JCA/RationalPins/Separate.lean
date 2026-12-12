import JCA.RationalPins.Distinct

namespace JCA.RationalTrees.Pins
variable {X Y : Type}

/-- Both old finite trees and trees carrying an accessible atom have
    an original symbol at the root. -/
def oldHead (x : T X) := x.val [] = some .atom ∨ x.val [] = some .fork

theorem atom_head {x : T X} (h : HasAtom x) : oldHead x := by
  cases h with
  | atom => exact .inl rfl
  | left | right => exact .inr rfl

theorem old_head {x : T X} (h : Old x) : oldHead x := by
  obtain ⟨t,rfl⟩ := h
  cases t with
  | node b args =>
    cases b
    · exact .inl rfl
    · exact .inr rfl

theorem fresh_pair (m : Monitor X) (s : Trace X) (p : Port) :
    ¬ (oldHead (pair m s p).1 ∧ oldHead (pair m s p).2) := by
  cases h : m.flip <;> cases p <;>
    simp [pair,swapIf,h,localPair,oldHead,tag,zero,leaf,atom,nil]

variable (stamp exit : Monitor X → Idx → Y)

theorem fresh (m : Monitor X) (p : Port) (v w : Y → T X) :
    ¬ (oldHead ((pin stamp exit false m p).val v) ∧
       oldHead ((pin stamp exit true m p).val w)) := by
  have h := fresh_pair m (reading stamp exit m v w) p
  rw [← read_pair] at h
  exact h

theorem separate (m : Monitor X) (p : Port) (v w : Y → T X) :
    ¬ (HasAtom ((pin stamp exit false m p).val v) ∧
       HasAtom ((pin stamp exit true m p).val w)) :=
  fun h => fresh stamp exit m p v w ⟨atom_head h.1,atom_head h.2⟩

theorem exclude_old (m : Monitor X) (p : Port) (v w : Y → T X) :
    ¬ (Old ((pin stamp exit false m p).val v) ∧ Old ((pin stamp exit true m p).val w)) :=
  fun h => fresh stamp exit m p v w ⟨old_head h.1,old_head h.2⟩

end JCA.RationalTrees.Pins

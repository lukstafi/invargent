import JCA.RationalPins.Syntax

namespace JCA.RationalTrees.Pins
variable {X Y : Type} (stamp exit : Monitor X → Idx → Y)

/-- Each constructor used at the root of a monitor pin identifies
    which side of the local pair it represents. -/
def second : Letter X → Bool
  | .atom | .nil => false
  | .payload _ b _ | .tag _ b _ | .clock _ b _ => b
  | .fork | .tick | .cons => true

theorem sides (m : Monitor X) (p : Port) :
    second (localPins stamp exit m p).1.head = false ∧
    second (localPins stamp exit m p).2.head = true := by
  cases p with
  | clock =>
    rw [localPins]
    split <;> exact ⟨rfl,rfl⟩
  | _ => exact ⟨rfl,rfl⟩

theorem phase (m : Monitor X) (p : Port) :
    second (pin stamp exit false m p).head = m.flip := by
  cases eq : m.flip <;>
    simp [pin,swapIf,eq,(sides stamp exit m p).1,(sides stamp exit m p).2]

theorem heads (m : Monitor X) (p : Port) :
    (pin stamp exit false m p).head ≠ (pin stamp exit true m p).head := by
  intro h
  have eq := congrArg second h
  cases a : m.flip <;>
    simp [pin,swapIf,a,(sides stamp exit m p).1,(sides stamp exit m p).2] at eq

/-- Only stop pins depend on coordinates. A pair can always be
    understood as a local monitor pair at a suitable trace. -/
def reading (m : Monitor X) (v w : Y → T X) : Trace X where
  tail _ := nil
  mid _ := nil
  stamp i := observe m v w (stamp m i)
  exit i := observe m v w (exit m i)

theorem read_pair (m : Monitor X) (p : Port) (v w : Y → T X) :
    ((pin stamp exit false m p).val v,(pin stamp exit true m p).val w) =
      pair m (reading stamp exit m v w) p :=
  pin_pair stamp exit m p v w _ (fun _ => rfl) (fun _ => rfl)

end JCA.RationalTrees.Pins

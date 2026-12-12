import JCA.Programs.Context

namespace JCA.Programs.Fixed.Pin
open Binary Chains

variable {I C X : Type} [DecidableEq I] [DecidableEq C] (M : System I C X) (x : X)

abbrev Param (I X : Type) := (Option I × X) ⊕ Goal

def rest : Open (Option I) C (Option I × X) :=
  pack (M.goals.items.map fun i => paint (some i) (M.lhs i))

theorem first_goal (w : Data C) :
    left M x w .test = cell (paint none (ground w)) (rest M) := by
  unfold left System.leftGoal pin System.augment
  simp only [List.map_cons,List.map_map,Function.comp_def,pack]
  rfl

def path : Context (Param I X) :=
  let L := M.augment.alphabet
  let tail : Bin (Param I X) := encode L (fun h => .hole (.inl h)) (rest M)
  Context.first L (.inr .test)
    (Context.first L (.inl .cell) .here [tail]) [.hole (.inr .test)]

/-- There is one varying ground type, at one fixed path in the
    consumption of the test proof. -/
theorem at_blank [DecidableEq X] (w : Data C) :
    (matchOf M x w).U false blank = (path M).write (Signature.ground (word M w)) := by
  rw [← Context.fill_ground,path,Context.first_fill,Context.first_fill,Context.fill]
  let d : Option I × X → Bin (Param I X) := fun h => .hole (.inl h)
  change Signature.embed (Binary.cell M.augment.alphabet .test
    (encode M.augment.alphabet d (left M x w .test)) (.hole (.inr .test))) = _
  rw [first_goal,Chains.cell,encode]
  change Signature.embed (Binary.cell M.augment.alphabet .test
    (suffix M.augment.alphabet 0 (.inl .cell)
      [encode M.augment.alphabet d (paint none (ground w)),encode M.augment.alphabet d (rest M)])
    (.hole (.inr .test))) = _
  rw [paint_word]
  rfl

/-- The program functional really changes for every new input. -/
theorem blank_inj [DecidableEq X] {w v : Data C}
    (h : (matchOf M x w).U false blank = (matchOf M x v).U false blank) : w = v := by
  rw [at_blank,at_blank] at h
  exact input_inj M ((path M).write_inj h)

end JCA.Programs.Fixed.Pin

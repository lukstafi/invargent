import JCA.FixedSamples.Quartic

namespace JCA.FixedSamples.Examples
open Pattern Constants Programs LinearExamples

abbrev rank : Bool → Nat := fun _ => 0
def only : ∀ s, rank s = 0 := fun _ => rfl
def a : Tree rank := atom false rfl
def b : Tree rank := atom true rfl

def symbols : Roster Bool := ⟨[false,true],by decide,by decide⟩
def variables := coords 2
def colors : Constraint rank (Fin 2) := [⟨.hole 0,lift a⟩,⟨.hole 1,lift b⟩]
def equal : Constraint rank (Fin 2) := [⟨.hole 0,.hole 1⟩]
def left : Fin 2 → Pattern rank Unit := fun i => if i = 0 then lift a else hole ()
def right : Fin 2 → Pattern rank Unit := fun i => if i = 1 then lift b else hole ()
def both : Fin 2 → Pattern rank Unit := fun i => if i = 0 then lift a else lift b
def shared : Fin 2 → Pattern rank Unit := fun _ => hole ()

theorem linear_both : Independent variables.items [both] := by
  simp [Independent,Restricted.Linear]
  decide

/-- The pinned example disagrees with the conclusion when every
    valuation is active. -/
theorem violates : ¬Plain [] equal [both] := by
  rw [← solve_iff symbols _ _ _ _ only a linear_both]
  decide

/-- The same example can disagree with the premise. The premise has
    its own active witness. -/
theorem separate : Plain equal [] [both] :=
  (solve_iff symbols _ _ _ _ only a linear_both).mp (by decide)

example : solve symbols variables equal colors [both] = false := by decide

-- Without linearity the algorithm treats equal blanks independently.
example : solve symbols variables [] colors [shared] = true := by decide

theorem repeated : ¬Independent variables.items [shared] := by
  simp [Independent,Restricted.Linear]
  decide

theorem shared_impossible : ¬Plain [] colors [shared] := by
  rintro ⟨_,_,ok,meets⟩
  obtain ⟨g,h,ρ,eq⟩ := meets shared (.head _)
  have active := (ok ()).2 g h (by simp [Holds])
  have pins : g 0 = a ∧ g 1 = b := by simpa [Holds,colors,eval] using active
  have same : a = b := pins.1.symm.trans ((eq 0).trans ((eq 1).symm.trans pins.2))
  exact Bool.false_ne_true (atom_inj same)

end JCA.FixedSamples.Examples

import InvarGenT.Multi.Controls
import InvarGenT.Multi.Certificate

namespace InvarGenT.Lattice.Multi.Controls

def supplied : Terms plain := fun x => if x = 2 then .name 0 else .name 1

theorem checked : (splitTask true).certify supplied := by
  rw [Task.certify_iff]
  refine ⟨by simp [Task.Fresh,Point.names,splitTask],?_,fun a _ ρ _ e me => ?_⟩
  · rw [← Task.checkScope_iff]; decide
  · simp [splitTask] at me
    rcases me with rfl | rfl | rfl <;> exact a.d.refl _

/-- Hiding the first input leaves the existential and pinned equations
    valid. Only the binder's scope check notices the illegal dependency. -/
theorem hindsight :
    plain.accept (splitTask false).request ∧
    plain.accept ((splitTask false).pinned supplied) ∧
    (splitTask false).certify supplied = false ∧
    ¬ (splitTask false).Solvable .finiteJoins := by
  have ok := (Bool.and_eq_true_iff.mp checked).2
  refine ⟨?_,ok,by decide,?_⟩
  · let D := splitTask true
    rw [Order.accept_iff]
    exact ⟨trivial,fun w ρ => D.discharge ((D.certify_iff _).mp checked).2.1 _ _
      (plain.valid ok w ρ)⟩
  rw [split_iff]
  decide

theorem wrong_value :
    (splitTask true).checkScope (fun _ => .top) ∧
    (splitTask true).certify (fun _ => .top) = false := by decide

/-- A hidden name in the premise would be rebound after the split.
    The symbolic checker requires alpha-renaming before export. -/
def shadowed : Task plain :=
  ⟨[⟨.name 0,.bot⟩],[⟨.name 0,.bot⟩],[0],fun _ => []⟩

theorem fresh_required :
    shadowed.Solution .finiteJoins (fun _ => .bot) ∧
    shadowed.certify (fun _ => .bot) = false := by
  refine ⟨⟨shadowed.default_scoped,fun a _ _ _ e me => ?_⟩,by decide⟩
  cases List.mem_singleton.mp me
  exact a.d.refl _

end InvarGenT.Lattice.Multi.Controls

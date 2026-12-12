import InvarGenT.Multi.Stages
import InvarGenT.Multi.Controls

namespace InvarGenT.Lattice.Multi.Controls

/-- The first binding copies the input. The second copies the first.
    Omitting the visible-scope inclusion check would leak input 2. -/
def relay (allow : Bool) : Task plain :=
  ⟨[],[⟨.name 0,.name 2⟩,⟨.name 2,.name 0⟩,⟨.name 0,.name 1⟩,⟨.name 1,.name 0⟩],
    [0,1],fun x => if x == 0 || allow then [2] else []⟩

def forward : Terms plain := fun x => if x = 0 then .name 2 else .name 0

theorem copied : (relay true).Legal forward [1,0] ∧
    (relay true).expand forward [1,0] 1 = .name 2 := by
  constructor
  · simp [Task.Legal,Task.Fits,relay,forward,Tree.reads,Task.available]
  · rfl

theorem illegal : ¬ (relay false).Legal forward [1,0] := by
  simp [Task.Legal,Task.Fits,relay,forward,Tree.reads,Task.available]

theorem meets_goals (a : Model plain) (ρ : Name → a.d.V) (b : Bool) :
    Satisfies a (Task.run a ρ forward [1,0]) (relay b).goals := by
  intro e m
  simp [relay] at m
  rcases m with rfl | rfl | rfl | rfl <;> exact a.d.refl _

theorem staged_iff_visible (r : Reading) (b : Bool) :
    (relay b).Staged r [1,0] ↔ b := by
  cases b with
  | true => exact iff_of_true ⟨forward,copied.1,fun a _ ρ _ => meets_goals a ρ _⟩ rfl
  | false =>
    have all : ∀ x, x ∈ [1,0] ↔ x ∈ (relay false).hidden := by simp [relay,or_comm]
    rw [← Task.solve_staged all r 0]
    cases r <;> decide

end InvarGenT.Lattice.Multi.Controls

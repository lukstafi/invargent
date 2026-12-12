import InvarGenT.Multi.Plan

namespace InvarGenT.Lattice.Multi.Task
variable {p : Order} (D : Task p)

/-- Direction and pinning are search choices. Even an invalid plan (one
    leaving some branching) gives a complete test. -/
def byPlan : Plan p → Option (Table p)
  | (.low,pins) => D.system.solvePinned D.cells pins
  | (.high,pins) => Bits.flip <$> D.system.dual.solvePinned D.cells pins

theorem byPlan_sound {q : Plan p} {f : Table p} (yes : D.byPlan q = some f) :
    D.Good f := by
  rw [← system_iff]
  obtain ⟨d,pins⟩ := q
  cases d with
  | low => exact System.pinned_sound yes
  | high =>
    rw [byPlan] at yes
    obtain ⟨b,win,rfl⟩ := Option.map_eq_some.mp yes
    exact (D.system.dual_iff b).mp (System.pinned_sound win)

theorem byPlan_iff (q : Plan p) : (D.byPlan q).isSome ↔ ∃ f, D.Good f := by
  constructor
  · intro hit
    obtain ⟨f,found⟩ := Option.isSome_iff_exists.mp hit
    exact ⟨f,D.byPlan_sound found⟩
  · rintro ⟨f,ok⟩
    have m := (D.system_iff _).mpr ok
    obtain ⟨d,pins⟩ := q
    cases d with
    | low => exact (System.pinned_complete D.cover pins).mpr ⟨_,m⟩
    | high =>
      rw [byPlan,Option.isSome_map,System.pinned_complete D.dual_cover]
      exact ⟨Bits.flip f,(D.system.dual_iff _).mpr (by simpa)⟩

/-- Search direction and output normal form can be chosen separately. -/
def chooseTable (budget : Nat) :=
  if D.horn .low then D.search .low
  else if D.horn .high then D.search .high
  else match D.plan budget with
    | some q => D.byPlan q
    | none => D.search .low

theorem chosen {budget : Nat} {f : Table p} (yes : D.chooseTable budget = some f) :
    D.Good f := by
  unfold chooseTable at yes
  split at yes
  · exact D.found yes
  split at yes
  · exact D.found yes
  split at yes
  · exact D.byPlan_sound yes
  · exact D.found yes

theorem chooseTable_iff (budget : Nat) :
    (D.chooseTable budget).isSome ↔ ∃ f, D.Good f := by
  unfold chooseTable
  split
  · exact D.search_iff _
  split
  · exact D.search_iff _
  split
  · exact D.byPlan_iff _
  · exact D.search_iff _

end InvarGenT.Lattice.Multi.Task

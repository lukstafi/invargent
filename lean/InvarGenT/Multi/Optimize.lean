import InvarGenT.Multi.Plan

namespace InvarGenT.Lattice.Multi.Task
variable {p : Order} (D : Task p)

/-- Direction and pinning are search choices. Even an invalid plan (one
    leaving some branching) gives a complete test. -/
def byPlan : Plan p → Option (Table p)
  | (.low,pins) => D.sparse.solvePinned D.projectedCells pins
  | (.high,pins) => Bits.flip <$> D.sparse.dual.solvePinned D.projectedCells pins

theorem byPlan_sound {q : Plan p} {f : Table p} (yes : D.byPlan q = some f) :
    D.Good f := by
  rw [← sparse_iff]
  obtain ⟨d,pins⟩ := q
  cases d with
  | low => exact System.pinned_sound yes
  | high =>
    rw [byPlan] at yes
    obtain ⟨b,win,rfl⟩ := Option.map_eq_some.mp yes
    exact (D.sparse.dual_iff b).mp (System.pinned_sound win)

theorem byPlan_iff (q : Plan p) : (D.byPlan q).isSome ↔ ∃ f, D.Good f := by
  constructor
  · intro hit
    obtain ⟨f,found⟩ := Option.isSome_iff_exists.mp hit
    exact ⟨f,D.byPlan_sound found⟩
  · rintro ⟨f,ok⟩
    have m := (D.sparse_iff _).mpr ok
    obtain ⟨d,pins⟩ := q
    cases d with
    | low => exact (System.pinned_complete D.projected_cover pins).mpr ⟨_,m⟩
    | high =>
      rw [byPlan,Option.isSome_map,System.pinned_complete D.projected_dual_cover]
      exact ⟨Bits.flip f,(D.sparse.dual_iff _).mpr (by simpa)⟩

/-- Search direction and output normal form can be chosen separately. -/
def chooseTable (budget : Nat) :=
  if D.horn .low then D.sparseSearch .low
  else if D.horn .high then D.sparseSearch .high
  else match D.plan budget with
    | some q => D.byPlan q
    | none => D.sparseSearch .low

theorem chosen {budget : Nat} {f : Table p} (yes : D.chooseTable budget = some f) :
    D.Good f := by
  unfold chooseTable at yes
  split at yes
  · exact D.sparse_found yes
  split at yes
  · exact D.sparse_found yes
  split at yes
  · exact D.byPlan_sound yes
  · exact D.sparse_found yes

theorem chooseTable_iff (budget : Nat) :
    (D.chooseTable budget).isSome ↔ ∃ f, D.Good f := by
  unfold chooseTable
  split
  · exact D.sparseSearch_iff _
  split
  · exact D.sparseSearch_iff _
  split
  · exact D.byPlan_iff _
  · exact D.sparseSearch_iff _

end InvarGenT.Lattice.Multi.Task

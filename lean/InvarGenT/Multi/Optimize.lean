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

/-- First try the source-level Horn tests. Otherwise look for a minimum
    plan under the budget. If this fails, branch as needed without pins. -/
def optimize (r : Reading) (budget : Nat) : Option (Terms p) :=
  if D.horn .low then D.synthesize r .low
  else if D.horn .high then D.synthesize r .high
  else if D.live r then
    match D.plan budget with
    | none => D.synthesize r .low
    | some q => D.reconstruct q.1 <$> D.byPlan q
  else some (extreme p .low)

theorem optimize_sound {r : Reading} {budget : Nat} {t : Terms p}
    (yes : D.optimize r budget = some t) : D.Solution r t := by
  rw [optimize] at yes
  split at yes
  · exact D.sound yes
  split at yes
  · exact D.sound yes
  split at yes
  · rename_i feasible
    have live := (D.live_iff _).mp feasible
    split at yes
    · exact D.sound yes
    · rename_i q _
      obtain ⟨f,win,rfl⟩ := Option.map_eq_some.mp yes
      have ok := D.byPlan_sound win
      cases q.1 with
      | low => exact ⟨D.lower_scope f,(D.local_iff live _).mp (D.lower_local ok)⟩
      | high => exact ⟨D.upper_scope f,(D.local_iff live _).mp (D.upper_local ok)⟩
  · rename_i no
    cases yes
    exact ⟨D.default_scoped,D.vacuous (fun h => no ((D.live_iff r).mpr h)) _⟩

theorem optimize_iff (r : Reading) (budget : Nat) :
    (D.optimize r budget).isSome ↔ D.Solvable r := by
  rw [optimize]
  split
  · exact D.synthesize_iff ..
  split
  · exact D.synthesize_iff ..
  rw [table_iff]
  split
  · rename_i yes
    rw [or_iff_right (fun no => no ((D.live_iff r).mp yes))]
    split
    · rw [synthesize_iff,table_iff,or_iff_right (fun no => no ((D.live_iff r).mp yes))]
    · rw [Option.isSome_map,byPlan_iff]
  · rename_i no
    exact iff_of_true rfl (.inl fun h => no ((D.live_iff r).mpr h))

end InvarGenT.Lattice.Multi.Task

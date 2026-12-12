import InvarGenT.Multi.Projection
import InvarGenT.Multi.Compact

namespace InvarGenT.Lattice.Multi.Task
variable {p : Order} (D : Task p)

/-- This path never builds the global product of visible inputs.
    Test the premise alone, then project separately for each output
    and each comparison. -/
def projected (r : Reading) (d : Direction) : Option (Terms p) :=
  if D.initial r then D.compact d <$> D.sparseSearch d else some (extreme p d)

theorem projected_iff (r : Reading) (d : Direction) :
    (D.projected r d).isSome ↔ D.Solvable r := by
  rw [projected,table_iff]
  have eq := D.initial_iff r
  split
  · rename_i yes
    rw [Option.isSome_map,sparseSearch_iff,or_iff_right (fun no => no (eq.mp yes))]
  · rename_i no
    exact iff_of_true rfl (.inl fun h => no (eq.mpr h))

theorem projected_sound {r : Reading} {d : Direction} {t : Terms p}
    (yes : D.projected r d = some t) : D.Solution r t := by
  rw [projected] at yes
  split at yes
  · obtain ⟨_,ok,rfl⟩ := Option.map_eq_some.mp yes
    exact D.compact_solution (D.sparse_found ok) d r
  · rename_i no
    cases yes
    refine ⟨?_,D.vacuous (fun h => no ((D.initial_iff r).mpr h)) _⟩
    cases d <;> simp [Scoped,extreme,Tree.InScope,Tree.reads]

end InvarGenT.Lattice.Multi.Task

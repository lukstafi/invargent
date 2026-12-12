import InvarGenT.Multi.Projection
import InvarGenT.Multi.Compact

namespace InvarGenT.Lattice.Multi.Task
variable {p : Order} (D : Task p)

theorem projected_cover : D.sparse.Covered D.projectedCells := by
  intro q m c h
  exact (D.same_cells _).mpr (D.cover _ ((D.same_rules _).mp m) c h)

theorem projected_dual_cover : D.sparse.dual.Covered D.projectedCells := by
  intro q m c h
  obtain ⟨r,mr,rfl⟩ := List.mem_map.mp m
  exact (D.same_cells _).mpr (D.dual_cover _
    (List.mem_map.mpr ⟨_,(D.same_rules _).mp mr,rfl⟩) c h)

def sparseSearch : Direction → Option (Table p)
  | .low => D.sparse.solve D.projectedCells
  | .high => D.sparse.downward D.projectedCells

theorem sparseSearch_iff (d : Direction) : (D.sparseSearch d).isSome ↔ ∃ f, D.Good f := by
  cases d with
  | low => simp only [sparseSearch,System.complete D.projected_cover,sparse_iff]
  | high => simp only [sparseSearch,System.downward_complete D.projected_dual_cover,sparse_iff]

theorem sparse_found {d : Direction} {f : Table p} (ok : D.sparseSearch d = some f) :
    D.Good f := by
  rw [← D.sparse_iff]
  cases d with
  | low => exact System.sound ok
  | high => exact System.downward_sound ok

def pick (f : Table p) (x : Name) (b : Bool) :=
  (D.projectedCells.filter fun c => c.output == x && f c == b).map (fun c => D.lookup c false)

theorem pick_iff (f : Table p) (x : Name) (b : Bool) (v : Point p) :
    v ∈ D.pick f x b ↔ v ∈ D.selected f x b := by
  simp only [pick,selected,List.mem_map,List.mem_filter,same_cells]

def build (d : Direction) (f : Table p) : Terms p := fun x =>
  Normal.term d.bit (Normal.compress d.bit (D.visible x) (D.pick f x d.bit))

theorem build_eq (d : Direction) (f : Table p) (x : Name) (v : Point p) :
    v.val (D.build d f x) = v.val (D.reconstruct d f x) := by
  have same : v.val (D.build d f x) = d.bit ↔ v.val (D.compact d f x) = d.bit := by
    simp only [build,compact,form,Normal.compress_iff,pick_iff]
  have recover : ∀ b x y : Bool, (x = b ↔ y = b) → x = y := by decide
  exact (recover _ _ _ same).trans (D.compact_eq ..)

theorem build_solution {f : Table p} (ok : D.Good f) (d : Direction) (r : Reading) :
    D.Solution r (D.build d f) := by
  have sc : D.Reduced (D.build d f) := fun _ => Normal.in_scope (Normal.uses _ _ _) _
  refine ⟨D.reduced_scoped sc,?_⟩
  by_cases live : r.Live D.pre
  · apply (D.local_iff live _).mp
    have same (v : Point p) : (fun x => v.val (D.build d f x)) =
        (fun x => v.val (D.compact d f x)) := by
      funext x
      rw [build_eq,compact_eq]
    intro v pre
    rw [same]
    exact (D.local_iff live _).mpr (D.compact_solution ok d r).2 v pre
  · exact D.vacuous live _

def initial (r : Reading) := ({D with goals := []} : Task p).live r

theorem initial_iff (r : Reading) : D.initial r ↔ r.Live D.pre :=
  ({D with goals := []} : Task p).live_iff r

/-- This path never builds the global product of visible inputs.
    Test the premise alone, then project separately for each output
    and each comparison. -/
def projected (r : Reading) (d : Direction) : Option (Terms p) :=
  if D.initial r then D.build d <$> D.sparseSearch d else some (extreme p d)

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
    exact D.build_solution (D.sparse_found ok) d r
  · rename_i no
    cases yes
    refine ⟨?_,D.vacuous (fun h => no ((D.initial_iff r).mpr h)) _⟩
    cases d <;> simp [Scoped,extreme,Tree.InScope,Tree.reads]

end InvarGenT.Lattice.Multi.Task

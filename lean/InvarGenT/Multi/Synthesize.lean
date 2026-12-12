import InvarGenT.Multi.Compile

namespace InvarGenT.Lattice.Multi

inductive Direction where
  | low
  | high

namespace Task
variable {p : Order} (D : Task p)

def search : Direction → Option (Table p)
  | .low => D.system.solve D.cells
  | .high => D.system.downward D.cells

theorem found {f : Table p} {d : Direction} (ok : D.search d = some f) : D.Good f := by
  rw [← system_iff]
  cases d with
  | low => exact System.sound ok
  | high => exact System.downward_sound ok

theorem search_iff (d : Direction) : (D.search d).isSome ↔ ∃ f, D.Good f := by
  cases d with
  | low => simp only [search,System.complete D.cover,system_iff]
  | high => simp only [search,System.downward_complete D.dual_cover,system_iff]

def reconstruct : Direction → Table p → Terms p
  | .low => D.lower
  | .high => D.upper

def extreme (p : Order) : Direction → Terms p
  | .low => fun _ => .bot
  | .high => fun _ => .top

/-- No fuel or candidate pool parameter. A failure rules out all tuples
    of terms, regardless of their sizes. -/
def synthesize (r : Reading) (d := Direction.low) : Option (Terms p) :=
  if D.live r then D.reconstruct d <$> D.search d else some (extreme p d)

theorem synthesize_iff (r : Reading) (d : Direction) :
    (D.synthesize r d).isSome ↔ D.Solvable r := by
  rw [synthesize,table_iff]
  split
  · rename_i yes
    rw [Option.isSome_map,search_iff,or_iff_right (fun no => no ((D.live_iff r).mp yes))]
  · rename_i no
    exact iff_of_true rfl (.inl fun h => no ((D.live_iff r).mpr h))

theorem realized {t : Terms p} {r : Reading} {d : Direction}
    (live : r.Live D.pre) (ok : D.synthesize r d = some t) :
    ∃ f, D.search d = some f ∧ D.reconstruct d f = t := by
  rw [synthesize,if_pos ((D.live_iff r).mpr live)] at ok
  exact Option.map_eq_some.mp ok

theorem sound {t : Terms p} {r : Reading} {d : Direction}
    (ok : D.synthesize r d = some t) : D.Solution r t := by
  by_cases live : r.Live D.pre
  · obtain ⟨f,yes,rfl⟩ := D.realized live ok
    have good := D.found yes
    cases d with
    | low => exact ⟨D.lower_scope f,(D.local_iff live _).mp (D.lower_local good)⟩
    | high => exact ⟨D.upper_scope f,(D.local_iff live _).mp (D.upper_local good)⟩
  · rw [synthesize,if_neg (fun h => live ((D.live_iff r).mp h))] at ok
    cases ok
    refine ⟨?_,D.vacuous live _⟩
    cases d <;> simp [Scoped,extreme,Tree.InScope,Tree.reads]

/-- Refutations consist of a live premise and a finite tree of forced
    or branching bit choices in the compiled comparison system. -/
theorem refuted_iff (r : Reading) :
    ¬ D.Solvable r ↔ r.Live D.pre ∧ D.system.Refuted (fun _ => false) := by
  constructor
  · intro no
    have live : r.Live D.pre := Classical.byContradiction fun dead =>
      no ⟨_,D.default_scoped,D.vacuous dead _⟩
    refine ⟨live,System.refutation D.cover List.countP_le_length ?_⟩
    change D.search .low = none
    cases h : D.search .low with
    | none => rfl
    | some f => exact (no ((D.table_iff r).mpr (.inr ⟨f,D.found h⟩))).elim
  · rintro ⟨live,bad⟩ yes
    obtain ⟨f,ok⟩ := ((D.table_iff r).mp yes).resolve_left (fun no => no live)
    exact bad.no_model (fun _ h => by contradiction) ((D.system_iff f).mpr ok)

/-- A printable finite result, one entry per hidden name. -/
def bindings (t : Terms p) := (unique D.hidden).map fun x => (x,t x)

theorem binding_iff (t : Terms p) (x : Name) (u : Tree p) :
    (x,u) ∈ D.bindings t ↔ x ∈ D.hidden ∧ t x = u := by
  simp only [bindings,List.mem_map,mem_unique,Prod.mk.injEq]
  constructor
  · rintro ⟨_,m,rfl,rfl⟩
    exact ⟨m,rfl⟩
  · rintro ⟨m,rfl⟩
    exact ⟨x,m,rfl,rfl⟩

end Task
end InvarGenT.Lattice.Multi

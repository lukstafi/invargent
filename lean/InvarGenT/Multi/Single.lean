import InvarGenT.Multi.Solve

namespace InvarGenT.Lattice.Multi

def single {p : Order} (pre goals : List (Edge p)) (x : Name) (s : List Name) : Task p :=
  ⟨pre,goals,[x],fun _ => s⟩

namespace single
variable {p : Order} (pre goals : List (Edge p)) (x : Name) (s : List Name)

theorem independent : (single pre goals x s).Independent := by
  intro e m
  refine ⟨x,.head _,List.mem_filter.mpr ⟨m,decide_eq_true ?_⟩⟩
  exact fun _ _ mem => List.mem_singleton.mp mem

theorem solution_iff (t : Terms p) :
    (single pre goals x s).Solution .finiteJoins t ↔
      (t x).InScope ((single pre goals x s).available x) ∧ Search.Works pre goals x (t x) := by
  have sc : (single pre goals x s).Scoped t ↔
      (t x).InScope ((single pre goals x s).available x) :=
    List.forall_mem_singleton
  have eq (a : Model p) (ρ : Name → a.d.V) : (single pre goals x s).assign a ρ t =
      fun y => if y = x then (t x).eval a ρ else ρ y := by
    funext y
    by_cases h : y = x <;> simp [single,Task.assign,h]
  simp only [Task.Solution,sc,Task.Works,eq]
  rfl

theorem solvable_iff (fresh : x ∉ s) :
    (single pre goals x s).Solvable .finiteJoins ↔ Search.ExistsTerm pre goals x s := by
  have same (t : Tree p) :
      t.InScope ((single pre goals x s).available x) ↔ t.InScope s := by
    constructor
    · exact fun h y m => (List.mem_filter.mp (h _ m)).1
    · intro h y m
      have my := h _ m
      exact List.mem_filter.mpr ⟨my,decide_eq_true
        (fun hx => fresh ((List.mem_singleton.mp hx) ▸ my))⟩
  simp only [Task.Solvable,solution_iff,same]
  exact ⟨fun ⟨_,h⟩ => ⟨_,h⟩,fun ⟨t,h⟩ => ⟨fun _ => t,h⟩⟩

/-- Agreement with the existing complete single-output algorithm.
    Both procedures may choose different witnesses. -/
theorem agrees (fresh : x ∉ s) (budget : Nat) :
    ((single pre goals x s).solve .finiteJoins budget).isSome =
      (Search.quick pre goals x s).isSome := by
  rw [Bool.eq_iff_iff,Task.solve_iff,solvable_iff _ _ _ _ fresh,Search.fast_iff]

end single
end InvarGenT.Lattice.Multi

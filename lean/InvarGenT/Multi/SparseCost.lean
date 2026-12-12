import InvarGenT.Multi.Sparse

namespace InvarGenT.Lattice.Multi.Task
variable {p : Order} (D : Task p)

theorem projected_count : D.projectedCells.length = D.cells.length := by
  exact Nat.le_antisymm
    (nodup_size (nodup_unique _) fun _ => (D.same_cells _).mp)
    (nodup_size D.cells_nodup fun _ => (D.same_cells _).mpr)

/-- The width counts public names, including dependencies of every
    referenced output and every premise name. -/
def LocalWidth (w : Nat) :=
  (∀ x ∈ D.active, (D.context (D.visible x)).length ≤ w) ∧
  (∀ e ∈ D.goals, (D.context (D.relevant e)).length ≤ w)

def inputRows :=
  (D.active.map fun x => (Point.samples p (D.context (D.visible x))).length).sum +
  (D.goals.map fun e => (Point.samples p (D.context (D.relevant e))).length).sum

theorem input_bound {w : Nat} (h : D.LocalWidth w) :
    D.inputRows ≤ (D.active.length + D.goals.length) * (p.worlds.length * 2^w) := by
  rw [inputRows,Nat.add_mul]
  apply Nat.add_le_add
  · apply sum_budget
    intro x m
    rw [sample_count]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (h.1 x m))
  · apply sum_budget
    intro e m
    rw [sample_count]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (h.2 e m))

theorem rule_count {w : Nat} (h : D.LocalWidth w) :
    D.sparse.rules.length ≤ D.cells.length * D.cells.length +
      D.goals.length * (p.worlds.length * 2^w) := by
  rw [sparse,List.length_append,← D.projected_count]
  apply Nat.add_le_add
  · rw [links,List.length_flatMap]
    apply sum_budget
    intro c _
    rw [List.length_map]
    exact List.length_filter_le ..
  · rw [projectedGoals,List.length_flatMap]
    apply sum_budget
    intro e m
    rw [List.length_map,samples]
    apply Nat.le_trans (List.length_filter_le ..)
    rw [sample_count]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (h.2 e m))

theorem projected_states (d : Direction) (ok : D.horn d) :
    (match d with | .low => D.sparse | .high => D.sparse.dual).visits
      D.projectedCells.length (fun _ => false) ≤ D.cells.length + 1 := by
  rw [D.projected_count]
  apply System.horn_visits
  cases d with
  | low =>
    have h := D.horn_low ok
    simpa only [System.horn,List.all_eq_true,same_rules] using h
  | high =>
    have h := D.horn_high ok
    simpa only [System.horn,System.dual,List.all_eq_true,List.forall_mem_map,same_rules] using h

end InvarGenT.Lattice.Multi.Task

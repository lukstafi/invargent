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

theorem sparse_horn (ok : D.horn .low) : D.sparse.horn := by
  simpa only [System.horn,List.all_eq_true,same_rules] using D.horn_low ok

theorem sparse_dual_horn (ok : D.horn .high) : D.sparse.dual.horn := by
  simpa only [System.horn,System.dual,List.all_eq_true,List.forall_mem_map,same_rules]
    using D.horn_high ok

theorem projected_states (d : Direction) (ok : D.horn d) :
    (match d with | .low => D.sparse | .high => D.sparse.dual).visits
      D.projectedCells.length (fun _ => false) ≤ D.cells.length + 1 := by
  rw [D.projected_count]
  apply System.horn_visits
  cases d with
  | low => exact D.sparse_horn ok
  | high => exact D.sparse_dual_horn ok

variable {r : Reading} {t u : Terms p}

theorem projected_least (h : D.horn .low)
    (ok : D.projected r .low = some t) (other : D.Solution r u) : D.Below t u := by
  rw [projected] at ok
  split at ok
  · rename_i yes
    obtain ⟨f,win,rfl⟩ := Option.map_eq_some.mp ok
    have live := (D.initial_iff _).mp yes
    have m := D.tabulate_good false other.1 ((D.local_iff live _).mpr other.2)
    have bound := D.least_extension (f:=f) other.1 fun c _ =>
      System.least (System.deterministic (D.sparse_horn h)) win ((D.sparse_iff _).mpr m) c
    intro x mx
    apply always_le
    intro v bit
    rw [compact_eq] at bit
    exact bound x mx v.atBit v.env bit
  · cases ok
    exact fun _ _ a _ => a.d.least _

theorem projected_greatest (h : D.horn .high)
    (ok : D.projected r .high = some t) (other : D.Solution r u) : D.Below u t := by
  rw [projected] at ok
  split at ok
  · rename_i yes
    obtain ⟨f,win,rfl⟩ := Option.map_eq_some.mp ok
    have live := (D.initial_iff _).mp yes
    have m := D.tabulate_good true other.1 ((D.local_iff live _).mpr other.2)
    have bound := D.greatest_extension (f:=f) other.1 fun c _ =>
      System.greatest (System.deterministic (D.sparse_dual_horn h)) win ((D.sparse_iff _).mpr m) c
    intro x mx
    apply always_le
    intro v bit
    rw [compact_eq]
    exact bound x mx v.atBit v.env bit
  · cases ok
    exact fun _ _ a _ => a.d.greatest _

end InvarGenT.Lattice.Multi.Task

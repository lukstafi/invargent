import InvarGenT.Multi.Cost

namespace InvarGenT.Lattice.Multi
variable {α : Type} {p : Order}

theorem split_count {α : Type} (xs : List α) (f : α → Bool) :
    (xs.filter f).length + (xs.filter (fun x => !f x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x <;> simp only [List.filter_cons,h,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_false,if_true,List.length_cons] <;> omega

theorem nodup_size [DecidableEq α] {xs ys : List α} (no : xs.Nodup)
    (included : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp no
    have first := included x (.head _)
    have few : xs.length ≤ (ys.erase x).length :=
      ih tail fun y m => (List.mem_erase_of_ne (show y ≠ x from
        fun eq => fresh (eq ▸ m))).mpr (included _ (List.mem_cons_of_mem _ m))
    rw [List.length_erase_of_mem first] at few
    cases ys with
    | nil => contradiction
    | cons => simp only [List.length_cons] at *; omega

theorem choice_count (p : Order) (xs : List Name) :
    ((engine p).choices xs).length = 2^xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [Symbolic.Finite.choices,Pair.length_flat _ _ 2]
    · rw [List.length_cons,Nat.pow_succ,ih]
    · intro a
      rw [List.length_map]
      rfl

theorem sample_count (p : Order) (xs : List Name) :
    (Point.samples p xs).length = p.worlds.length * 2^xs.length := by
  rw [Point.samples,Pair.length_flat _ _ (2^xs.length)]
  intro a
  exact (List.length_map _).trans (choice_count p xs)

namespace Task
variable (D : Task p)

theorem row_bound : D.rows.length ≤ p.worlds.length * 2^D.inputs.length := by
  rw [← sample_count]
  exact List.length_filter_le ..

theorem cell_bound : D.cells.length ≤ D.active.length * D.rows.length := by
  apply Nat.le_trans (unique_length _)
  exact Nat.le_of_eq (Pair.length_flat _ _ _ (fun _ => List.length_map _))

/-- Each output needs at most one unknown per projection onto
    its visible names and generators. -/
theorem scope_bound : D.cells.length ≤
    (D.active.map fun x => p.worlds.length * 2^(D.visible x).length).sum := by
  let all := D.active.flatMap fun x => (Point.samples p (D.visible x)).map (D.cell x)
  have included : ∀ c ∈ D.cells, c ∈ all := by
    intro c mc
    obtain ⟨x,mx,u,_,rfl⟩ := (D.mem_cells _).mp mc
    obtain ⟨v,mv,same⟩ := u.sample (D.visible x)
    exact List.mem_flatMap.mpr ⟨x,mx,List.mem_map.mpr ⟨v,mv,(D.cell_eq ..).mpr same.symm⟩⟩
  simpa only [all,List.length_flatMap,List.length_map,sample_count] using
    nodup_size D.cells_nodup included

theorem rules_bound : D.system.rules.length ≤
    D.cells.length * D.cells.length + D.rows.length * D.goals.length := by
  rw [system,List.length_append]
  apply Nat.add_le_add
  · rw [links,List.length_flatMap]
    apply sum_budget
    intro a _
    rw [List.length_map]
    exact List.length_filter_le ..
  · exact Nat.le_of_eq (Pair.length_flat _ _ _ (fun _ => List.length_map _))

def treeNodes : Tree p → Nat
  | .meet l r | .join l r => treeNodes l + treeNodes r + 1
  | _ => 1

theorem translate_size (v : Point p) (t : Tree p) :
    (D.translate v t).nodes = treeNodes t := by
  induction t with
  | name x => by_cases h : x ∈ D.hidden <;> simp [translate,Circuit.nodes,treeNodes,h]
  | meet | join => simp_all [translate,Circuit.nodes,treeNodes]
  | _ => rfl

theorem horn_states (d : Direction) (ok : D.horn d) :
    (match d with | .low => D.system | .high => D.system.dual).visits
      D.cells.length (fun _ => false) ≤ D.cells.length + 1 := by
  cases d with
  | low => exact System.horn_visits (D.horn_low ok) _ _
  | high => exact System.horn_visits (D.horn_high ok) _ _

end Task
end InvarGenT.Lattice.Multi

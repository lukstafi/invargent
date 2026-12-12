import InvarGenT.Multi.Sharing

namespace InvarGenT.Lattice.Multi.Task
variable {p : Order}

private theorem bins (d : Direction) (xs : List Name) (es : List (Edge p)) (nd : xs.Nodup) :
    (xs.map (fun x => (es.filter fun e => d.head e == .name x).length)).sum ≤ es.length := by
  induction xs generalizing es with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    let rest := es.filter fun e => !(d.head e == Tree.name x)
    have same (y : Name) (m : y ∈ xs) :
        (es.filter fun e => d.head e == Tree.name y).length =
        (rest.filter fun e => d.head e == Tree.name y).length := by
      have ne : y ≠ x := fun eq => fresh (eq ▸ m)
      unfold rest
      rw [List.filter_filter]
      apply congrArg List.length
      apply List.filter_congr
      intro e _
      by_cases h : d.head e = Tree.name y
      · simp [h,ne]
      · simp [h]
    rw [List.map_cons,List.sum_cons,List.map_congr_left same]
    exact Nat.le_trans (Nat.add_le_add_left (ih rest tail) _)
      (Nat.le_of_eq (split_count es _))

variable (D : Task p)

def layerCost (d : Direction) := D.goals.length + (D.goals.map fun e => treeNodes (d.body e)).sum

theorem layer_bound (d : Direction) (t : Terms p) :
    (D.layer d t).length ≤ D.layerCost d := by
  have lengths (x : Name) (m : x ∈ unique D.hidden) :
      (D.outer d t x).length ≤ (D.goals.filter fun e => d.head e == Tree.name x).length := by
    have bound (xs : List (Tree p)) : (spine (!d.bit) xs).length ≤ xs.length := by
      cases xs with
      | nil => exact Nat.le_refl 0
      | cons => rw [spine_size,List.length_cons]; omega
    apply Nat.le_trans (bound _)
    rw [List.length_map,sources,if_pos ((mem_unique ..).mp m),List.length_map]
    exact Nat.le_refl _
  simp only [layer,List.length_append,List.length_map,List.length_flatMap,node_count,layerCost]
  apply Nat.add_le_add _ (Nat.le_refl _)
  apply Nat.le_trans _ (bins d _ D.goals (nodup_unique D.hidden))
  generalize unique D.hidden = xs at *
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact Nat.add_le_add (lengths _ (.head _)) (ih (fun _ m => lengths _ (.tail _ m)))

def pool (d : Direction) : Nat → List (Tree p)
  | 0 => [extreme p d 0]
  | n+1 => pool d n ++ D.layer d (D.rounds d n)

theorem shared (d : Direction) (n : Nat) :
    Contains (D.pool d n) (D.rounds d n) ∧
    (D.pool d n).length ≤ 1 + n * D.layerCost d := by
  induction n with
  | zero =>
    constructor
    · cases d <;> exact fun _ _ m => m
    · simp [pool]
  | succ n ih =>
    have base (k : Nat) : extreme p d 0 ∈ D.pool d k := by
      induction k with
      | zero => exact .head _
      | succ _ prev => exact List.mem_append_left _ prev
    refine ⟨D.advance_covered d (base _) ih.1,?_⟩
    rw [pool,List.length_append,Nat.succ_mul,← Nat.add_assoc]
    exact Nat.add_le_add ih.2 (D.layer_bound d _)

/-- All output trees together have a shared representation bounded
    by one initial constant and one layer of source terms plus at most
    one extra connective per comparison per round. -/
theorem direct_size (d : Direction) :
    ∃ pool : List (Tree p), pool.Nodup ∧ Contains pool (D.direct d) ∧
      pool.length ≤ 1 + D.hidden.length * D.layerCost d := by
  obtain ⟨all,bound⟩ := D.shared d D.hidden.length
  exact ⟨_,nodup_unique _,fun _ _ m => (mem_unique ..).mpr (all _ _ m),
    Nat.le_trans (unique_length _) bound⟩

end InvarGenT.Lattice.Multi.Task

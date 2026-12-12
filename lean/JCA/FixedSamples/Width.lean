import JCA.FixedSamples.Solve

namespace JCA.FixedSamples
open Programs DAG

variable {A V T : Type}

private def subsets : List T → List (List T)
  | [] => [[]]
  | x :: xs => let ys := subsets xs; ys ++ ys.map (x :: ·)

private theorem subsets_size (xs : List T) : (subsets xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [subsets,List.length_append,List.length_map,ih,List.length_cons,Nat.pow_succ]
    omega

private theorem subset_mem {row xs : List T} (h : row.Sublist xs) : row ∈ subsets xs := by
  induction h with
  | slnil => simp [subsets]
  | cons i _ ih => exact List.mem_append_left _ ih
  | cons₂ i _ ih => exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

structure Bounded (u : Space T) (table : List (List T)) : Prop where
  rows : table.length ≤ 2 ^ u.list.length
  each : ∀ r ∈ table, r.length ≤ u.list.length

variable [DecidableEq T] (u : Space T) (event : V → T → Bool)

theorem advance_bound (options : List V) (table : List (List T)) :
    Bounded u (advance u event options table) := by
  have sub {row} (mem : row ∈ advance u event options table) : row.Sublist u.list := by
    obtain ⟨v,_,r,_,rfl⟩ := (mem_advance ..).mp mem
    exact List.filter_sublist
  refine ⟨?_,fun _ h => (sub h).length_le⟩
  rw [← subsets_size]
  exact Decision.minimal (Decision.distinct_nodup _) (fun _ h => subset_mem (sub h))

theorem gather_bound (options : A → List V) (xs : List A) :
    Bounded u (gather u options event xs) := by
  cases xs with
  | nil =>
    refine ⟨Nat.one_le_two_pow,?_⟩
    simp [gather]
  | cons => exact advance_bound ..

variable [DecidableEq A] [DecidableEq V] (xs : Roster A) (vs : Space V)
    (d h : A → A) (ok : A → V → Bool)

/-- If the palette size is p, a fine row needs at most p entries.
    A middle row needs p+p² and a final row needs 2p². -/
theorem widths :
    let p := vs.list.length
    (∀ x, (offer vs ok x).length ≤ p) ∧
      (∀ a b, (fine xs vs d h ok a b).length ≤ 2^p) ∧
      (∀ a, (middle xs vs d h ok a).length ≤ 2^(p+p^2)) ∧
      (tables xs vs d h ok).length ≤ 2^(p^2+p^2) := by
  intro p
  refine ⟨fun x => List.length_filter_le _ _,fun _ _ => (gather_bound ..).rows,?_,?_⟩
  · intro a
    have bound : Bounded (midSpace vs) (middle xs vs d h ok a) := gather_bound ..
    simpa [midSpace,p] using bound.rows
  · have bound : Bounded (endSpace vs) (tables xs vs d h ok) := gather_bound ..
    simpa [endSpace,p] using bound.rows

end JCA.FixedSamples

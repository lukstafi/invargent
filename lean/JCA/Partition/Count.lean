import JCA.Strategy

namespace JCA.Partition

variable {X Y : Type}

open Classical in
/-- Count positions, retaining multiplicities. -/
noncomputable def count (xs : List X) (p : X → Prop) : Nat :=
  (xs.filter fun x => decide (p x)).length

@[simp] theorem count_nil (p : X → Prop) : count [] p = 0 := rfl

open Classical in
theorem count_cons (x : X) (xs : List X) (p : X → Prop) :
    count (x :: xs) p = (if p x then 1 else 0) + count xs p := by
  by_cases h : p x <;> simp [count,h,Nat.add_comm]

@[simp] theorem count_all (xs : List X) : count xs (fun _ => True) = xs.length := by
  simp [count]

theorem count_le (xs : List X) (p : X → Prop) : count xs p ≤ xs.length :=
  List.length_filter_le _ _

theorem count_full {xs : List X} {p : X → Prop} (sat : xs.length ≤ count xs p) :
    ∀ x ∈ xs, p x := by
  have eq := Nat.le_antisymm (count_le xs p) sat
  simpa [count,List.length_filter_eq_length_iff] using eq

theorem count_map (xs : List X) (f : X → Y) (p : Y → Prop) :
    count (xs.map f) p = count xs (fun x => p (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,count_cons,ih]

theorem count_append (xs ys : List X) (p : X → Prop) :
    count (xs ++ ys) p = count xs p + count ys p := by
  simp [count]

theorem count_mono {xs : List X} {p q : X → Prop}
    (imp : ∀ x ∈ xs, p x → q x) : count xs p ≤ count xs q := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [count_cons,count_cons]
    apply Nat.add_le_add _ (ih (fun y hy => imp y (.tail _ hy)))
    split
    · rename_i h
      rw [if_pos (imp x (.head _) h)]
      exact Nat.le_refl _
    · exact Nat.zero_le _

theorem count_more {xs : List X} {p q : X → Prop} {x : X}
    (imp : ∀ x ∈ xs, p x → q x) (mem : x ∈ xs) (no : ¬p x) (yes : q x) :
    count xs p < count xs q := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    have tail : ∀ y ∈ xs, p y → q y := fun y hy => imp _ (.tail _ hy)
    rw [count_cons,count_cons]
    rcases List.mem_cons.mp mem with rfl | h
    · rw [if_neg no,if_pos yes]
      have := count_mono tail
      omega
    · have := ih tail h
      by_cases hp : p a
      · rw [if_pos hp,if_pos (imp a (.head _) hp)]; omega
      · rw [if_neg hp]; omega

/-- A distinct list cannot be longer than one that contains all of it. -/
theorem length_le_cover {xs ys : List X} (nd : xs.Nodup)
    (sub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have hit := sub x (.head _)
    let less := ys.filter fun y => decide (y ≠ x)
    have lt : less.length < ys.length := by
      apply Nat.lt_of_not_ge
      intro bad
      have eq : less = ys := List.filter_sublist.eq_of_length_le bad
      have mem : x ∈ less := by rw [eq]; exact hit
      simp [less] at mem
    apply Nat.lt_of_le_of_lt _ lt
    apply ih tail
    intro y hy
    exact List.mem_filter.mpr ⟨sub _ (.tail _ hy),decide_eq_true (fun e => fresh (e ▸ hy))⟩

theorem length_le_count {xs ys : List X} {p : X → Prop} (nd : xs.Nodup)
    (sub : ∀ x ∈ xs, x ∈ ys ∧ p x) : xs.length ≤ count ys p := by
  classical
  unfold count
  apply length_le_cover nd
  intro x hx
  exact List.mem_filter.mpr ⟨(sub x hx).1,decide_eq_true (sub x hx).2⟩

end JCA.Partition

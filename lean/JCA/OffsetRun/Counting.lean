import JCA.OffsetRun.Moments

namespace JCA.OffsetRun.Counting
variable {X Y : Type}

theorem map_nodup {xs : List X} (nd : xs.Nodup) {f : X → Y}
    (inj : ∀ i j, f i = f j → i = j) : (xs.map f).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp (fun {i j} ne eq => ne (inj i j eq)) nd)

theorem flat_nodup {xs : List X} (nd : xs.Nodup) {f : X → List Y}
    (each : ∀ i, (f i).Nodup) (joint : ∀ i j z, z ∈ f i → z ∈ f j → i = j) :
    (xs.flatMap f).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun i _ => each i,List.Pairwise.imp ?_ nd⟩
  rintro i j ne z a _ b rfl
  exact ne (joint i j z a b)

theorem weight_sub {xs ys : List X} (w : X → Nat) (nd : xs.Nodup)
    (sub : ∀ x, x ∈ xs → x ∈ ys) : (xs.map w).sum ≤ (ys.map w).sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp (sub x (.head _))
    obtain ⟨miss,uniq⟩ := List.nodup_cons.mp nd
    have h : ∀ z, z ∈ xs → z ∈ a ++ b := by
      intro z m
      have mem := sub z (.tail _ m)
      simp only [List.mem_append,List.mem_cons] at mem ⊢
      rcases mem with l|rfl|r
      · exact .inl l
      · exact (miss m).elim
      · exact .inr r
    have le := ih uniq h
    simp only [List.map_append,List.map_cons,join_sum,List.sum_cons] at le ⊢
    omega

private theorem large (xs : List Nat) (nz : xs.length ≠ 0) (nd : xs.Nodup) (pos : ∀ x ∈ xs, 0 < x) :
    ∃ x ∈ xs, xs.length ≤ x := by
  apply Classical.byContradiction
  intro miss
  have more : (0 :: xs).Nodup := List.nodup_cons.mpr ⟨fun m => Nat.lt_irrefl _ (pos 0 m),nd⟩
  have le : (0 :: xs).length ≤ (List.range xs.length).length := by
    refine Thesis.Tuples.length_bound more ?_
    intro x m
    apply List.mem_range.mpr
    rcases List.mem_cons.mp m with rfl|mem
    · omega
    · exact Nat.lt_of_not_ge fun h => miss ⟨x,mem,h⟩
  simp at le
  omega

/-- Any list of m distinct positive numbers has sum at least m(m+1)/2. -/
theorem triangular (xs : List Nat) (nd : xs.Nodup) (pos : ∀ x ∈ xs, 0 < x) :
    xs.length * (xs.length+1) ≤ 2*xs.sum := by
  suffices ∀ n (xs : List Nat), xs.length = n → xs.Nodup →
      (∀ x ∈ xs, 0 < x) → n*(n+1) ≤ 2*xs.sum from this _ xs rfl nd pos
  intro n
  induction n with
  | zero => intros; simp
  | succ n ih =>
    intro xs len unique positive
    obtain ⟨x,mem,le⟩ := large xs (by omega) unique positive
    obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp mem
    have sl := (List.Sublist.refl a).append ((List.Sublist.refl b).cons x)
    simp only [List.length_append,List.length_cons] at len
    have prev := ih (a++b) (by rw [List.length_append]; omega)
      (unique.sublist sl) (fun y h => positive y (sl.subset h))
    rw [join_sum,List.sum_cons,Nat.succ_mul n,Nat.mul_succ n (n+1)]
    rw [join_sum] at prev
    rw [List.length_append,List.length_cons] at le
    omega

end JCA.OffsetRun.Counting

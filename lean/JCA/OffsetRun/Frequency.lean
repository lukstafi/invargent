import JCA.OffsetRun.Counting

namespace JCA.OffsetRun.Average
variable {n r : Nat}

private theorem discard (d : Nat) (xs : List Nat) :
    (xs.filter (· != d)).length + xs.count d = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases e : x = d <;> simp [List.count_cons,e] <;> omega

/-- Some value occurs at least as often as the average. -/
theorem frequency (pos : 0 < n) (xs : List Nat) (small : ∀ x ∈ xs, x < n) :
    ∃ d, xs.length ≤ n * xs.count d := by
  induction n generalizing xs with
  | zero => omega
  | succ n ih =>
    by_cases e : xs.length ≤ (n+1)*xs.count n
    · exact ⟨n,e⟩
    let ys := xs.filter (· != n)
    have eq : ys.length + xs.count n = xs.length := discard _ _
    have lt (x) (m : x ∈ ys) : x < n := by
      obtain ⟨h,ne⟩ := List.mem_filter.mp m
      have := small x h
      simp at ne
      omega
    have hn : 0 < n := by
      by_cases h : n = 0
      · have nil : ys = [] := by
          cases hy : ys with
          | nil => rfl
          | cons x t => have := lt x (by rw [hy]; exact .head _); omega
        rw [nil,List.length_nil] at eq
        rw [h] at eq e
        omega
      · omega
    obtain ⟨d,hd⟩ := ih hn ys lt
    have le : ys.count d ≤ xs.count d := List.Sublist.count_le d List.filter_sublist
    have h := Nat.le_trans hd (Nat.mul_le_mul_left n le)
    rw [Nat.succ_mul] at e
    have more : xs.count n < xs.count d := Nat.lt_of_mul_lt_mul_left (a := n) (by omega)
    exact ⟨d,by rw [Nat.succ_mul]; omega⟩

private theorem count_one (d : Nat) (xs : List Nat) (nd : xs.Nodup) : xs.count d ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨ne,h⟩ := List.nodup_cons.mp nd
    rw [List.count_cons]
    by_cases e : x = d
    · subst x
      simp [List.count_eq_zero_of_not_mem ne]
    · simpa [e] using ih h

def offsets (r a : Nat) (bs : List Nat) := bs.map fun b => a+r-b

def pairs (r : Nat) (as bs : List Nat) := as.flatMap fun a => offsets r a bs

def rest (r d : Nat) (as bs : List Nat) := as.filter fun a => !(offsets r a bs).contains d

theorem pair_length (r : Nat) (as bs : List Nat) : (pairs r as bs).length = as.length*bs.length := by
  unfold pairs offsets
  induction as <;> simp only [List.flatMap_nil,List.flatMap_cons,List.length_nil,List.length_cons,
    List.length_map,List.length_append,Nat.succ_mul,Nat.zero_mul] <;> omega

theorem survived (d : Nat) (as bs : List Nat) (nd : bs.Nodup) (small : ∀ b ∈ bs, b < r) :
    (rest r d as bs).length + (pairs r as bs).count d = as.length := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have unique : (offsets r a bs).Nodup := by
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ nd
      intro b c hb hc ne eq
      have := small b hb
      have := small c hc
      change a+r-b = a+r-c at eq
      omega
    have one := count_one d _ unique
    rw [show pairs r (a::as) bs = offsets r a bs ++ pairs r as bs from rfl,List.count_append,
      List.length_cons]
    unfold rest at *
    by_cases h : d ∈ offsets r a bs
    · have := List.count_pos_iff.mpr h
      simp [h] at ih ⊢
      omega
    · rw [List.count_eq_zero_of_not_mem h]
      simp [h] at ih ⊢
      omega

end JCA.OffsetRun.Average

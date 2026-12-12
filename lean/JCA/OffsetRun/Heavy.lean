import JCA.OffsetRun.Sparse
import JCA.OffsetRun.Pairs

namespace JCA.OffsetRun.Average
open Packing
variable {X : Type} {n r k l d : Nat}

private theorem minimum (f : X → Nat) (xs : List X) (h : 0 < xs.length) :
    ∃ i ∈ xs, ∀ j ∈ xs, f i ≤ f j := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases e : xs = []
    · exact ⟨x,.head _,by simp [e]⟩
    have hn : xs.length ≠ 0 := fun z => e (List.length_eq_zero_iff.mp z)
    obtain ⟨i,m,le⟩ := ih (by omega)
    by_cases cmp : f x ≤ f i
    · refine ⟨x,.head _,fun j h => ?_⟩
      rcases List.mem_cons.mp h with rfl|mem
      · exact Nat.le_refl _
      · exact Nat.le_trans cmp (le j mem)
    · refine ⟨i,.tail _ m,fun j h => ?_⟩
      rcases List.mem_cons.mp h with rfl|mem
      · omega
      · exact le j mem

def light (r k : Nat) (row : List Nat) := decide ((long r row).length ≤ k)

def cheap (r k : Nat) (rows : Rows n) (xs : List (Fin n)) :=
  xs.filter fun i => light r k (rows i)

theorem few (pos : 0 < r) (enough : 2*r < (d+1)*l) (room : k+d ≤ n)
    (rows : Rows n) (rigid : Rigid rows) :
    (cheap r k rows (range n)).length ≤ l := by
  apply Nat.le_of_not_lt
  intro more
  let xs := cheap r k rows (range n)
  have nd : xs.Nodup := (distinct n).sublist List.filter_sublist
  obtain ⟨i,m,le⟩ := minimum (fun x => (short r (rows x)).length) xs
    (Nat.lt_of_le_of_lt (Nat.zero_le _) more)
  have bound := of_decide_eq_true (List.mem_filter.mp m).2
  have e : l ≤ (xs.erase i).length := by
    rw [List.length_erase_of_mem m]
    exact Nat.le_sub_one_of_lt more
  exact sparse pos enough room rows rigid i bound (xs.erase i) (nd.erase i) nd.not_mem_erase e
    fun j h => le j (List.erase_subset h)

theorem long_weight (r : Nat) (row : List Nat) : (long r row).length*r ≤ row.sum := by
  induction row with
  | nil => simp [long]
  | cons x xs ih =>
    unfold long at *
    by_cases h : r ≤ x <;> simp [h,Nat.succ_mul] <;> omega

theorem either (r k : Nat) (rows : Rows n) (xs : List (Fin n)) :
    xs.length*((k+1)*r) ≤
    (xs.flatMap rows).sum + (cheap r k rows xs).length*((k+1)*r) := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.length_cons,Nat.succ_mul,List.flatMap_cons,join_sum]
    unfold cheap light at *
    by_cases h : (long r (rows i)).length ≤ k
    · simp only [List.filter_cons, h,decide_true,if_true,List.length_cons,
        Nat.succ_mul _ ((k+1)*r)]
      omega
    · have charge : (k+1)*r ≤ (rows i).sum :=
        Nat.le_trans (Nat.mul_le_mul_right _ (Nat.lt_of_not_ge h)) (long_weight r _)
      simp only [List.filter_cons,h,decide_false,Bool.false_eq_true,if_false]
      omega

def weight (rows : Rows n) := ((range n).flatMap rows).sum

/-- At most l rows can have k or fewer labels of size at least r. -/
theorem heavy (pos : 0 < r) (enough : 2*r < (d+1)*l) (room : k+d ≤ n)
    (rows : Rows n) (rigid : Rigid rows) : (n-l)*((k+1)*r) ≤ weight rows := by
  have cost := either r k rows (range n)
  rw [show (range n).length = n from List.length_ofFn] at cost
  have le := Nat.mul_le_mul_right ((k+1)*r) (few pos enough room rows rigid)
  unfold weight
  rw [Nat.sub_mul]
  omega

end JCA.OffsetRun.Average

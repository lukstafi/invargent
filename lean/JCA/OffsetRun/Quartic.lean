import JCA.OffsetRun.Universal
import JCA.OffsetRun.CurveCover

namespace JCA.OffsetRun.Curve
open Coverage
variable {n m p : Nat}

private theorem cap (hp : 0 < p) (i : Fin n) (a : Fin m) :
    label p i a ≤ m*(2*p) := by
  have h := Nat.mul_le_mul_right (2*p) a.isLt
  rw [Nat.succ_mul] at h
  have := Nat.mod_lt ((i.val+1)*(a.val*a.val)) hp
  unfold label mark
  omega

theorem cost_bound (hp : 0 < p) :
    cost (label (r := n) p) (Packing.range m) ≤ n*m*(m*(2*p)) := by
  have inner (i : Fin n) (as : List (Fin m)) :
      (as.map (label p i)).sum ≤ as.length*(m*(2*p)) := by
    induction as with
    | nil => simp
    | cons a as ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      have := cap hp i a
      omega
  have outer (is : List (Fin n)) :
      (is.flatMap fun i => (Packing.range m).map (label p i)).sum ≤ is.length*m*(m*(2*p)) := by
    induction is with
    | nil => simp
    | cons i is ih =>
      rw [List.flatMap_cons,join_sum,List.length_cons,Nat.succ_mul,Nat.add_mul]
      have e := inner i (Packing.range m)
      rw [Packing.range,List.length_ofFn] at e
      unfold Packing.range at *
      omega
  simpa only [cost,Average.weight,Packing.range,List.length_ofFn] using outer (Packing.range n)

def family (n : Nat) := label (r := n) (m := 3*n+1) (Primes.next (3*n+1))

theorem upper (n : Nat) : cost (family n) (Packing.range (3*n+1)) ≤ 8224*n^4 := by
  obtain ⟨h,lim,_⟩ := Primes.next_ok (n := 3*n+1) (Nat.succ_pos (3*n))
  apply Nat.le_trans (cost_bound (n := n) (m := 3*n+1) (p := Primes.next (3*n+1)) (by omega))
  by_cases z : n = 0
  · simp [z]
  have le : 3*n+1 ≤ 4*n := by omega
  have prime : Primes.next (3*n+1) ≤ 257*n := by omega
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ le)
    (Nat.mul_le_mul le (Nat.mul_le_mul_left 2 prime)))
  apply Nat.le_of_eq
  rw [show 8224 = 4*4*(2*257) from rfl,show n^4 = n*n*(n*n) by rw [← Nat.pow_two n,← Nat.pow_add]]
  ac_rfl

/-- At 3n+1 ports the total meets a universal lower bound up to a
    constant factor. The competitors may have any finite port list. -/
theorem optimal (n : Nat) :
    Coverage.Covers (family n) ∧ cost (family n) (Packing.range (3*n+1)) ≤ 8224*n^4 ∧
      ∀ {P : Type} (w : Fin n → P → Nat) (ports : List P),
        (∀ j, j ∈ ports) → Coverage.Covers w → n^4 ≤ 32*cost w ports := by
  obtain ⟨h,_,hp⟩ := Primes.next_ok (n := 3*n+1) (Nat.succ_pos (3*n))
  exact ⟨covers hp h,upper n,fun w ports => Coverage.lower w ports⟩

end JCA.OffsetRun.Curve

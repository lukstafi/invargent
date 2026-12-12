import JCA.OffsetRun.CoupledCost

namespace JCA.OffsetRun.Coupled
open Offsets Packing
variable {n : Nat} {P : Type}

/-- At arbitrary arity the first ⌊n/2⌋ groups can simulate
    independent auxiliary slots and independent translated groups. -/
theorem lower {w : Fin n → P → Nat} (positive : ∀ i j, 0 < w i j)
    (ok : Fits w) (ps : List P) (all : ∀ j, j ∈ ps) : n^4 ≤ 2592*Coverage.cost w ps := by
  by_cases big : 2 ≤ n
  · let m := n/2
    have h : 2*m ≤ n := by omega
    have le := project_cost h w ps
    have lo := Coverage.lower _ ps all (half h ok)
    have pow := Nat.pow_le_pow_left (show n ≤ 3*m by omega) 4
    rw [Nat.mul_pow] at pow
    omega
  · by_cases z : n = 0
    · simp [z]
    · obtain rfl : n = 1 := by omega
      have := unit_cost (by decide) positive ok ps all
      rw [Nat.one_pow]
      omega

theorem fifth {w : Fin n → Fin (n+1) → Nat} (positive : ∀ i j, 0 < w i j)
    (ok : Fits w) : n^5 ≤ 486*Coverage.cost w (range (n+1)) := by
  by_cases big : 2 ≤ n
  · let m := n/2
    have h : 2*m ≤ n := by omega
    have le := trim_cost h w
    have lo := OffsetRun.optimal ((Coverage.exact (fun _ _ => positive ..)).mp (trim h ok))
    have pow := Nat.pow_le_pow_left (show n ≤ 3*m by omega) 5
    rw [Nat.mul_pow] at pow
    omega
  · by_cases z : n = 0
    · simp [z]
    · obtain rfl : n = 1 := by omega
      have := unit_cost (by decide) positive ok (range (1+1)) visit
      rw [Nat.one_pow]
      omega

theorem grid_bound {w : Fin n → P → Nat} (ps : List P) {k : Nat} (h : ∀ i j, w i j ≤ k) :
    Coverage.cost w ps ≤ n*(ps.length*k) := by
  have row (i : Fin n) (xs : List P) : (xs.map (w i)).sum ≤ xs.length*k := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      have := h i x
      omega
  have all (is : List (Fin n)) : (is.flatMap fun i => ps.map (w i)).sum ≤ is.length*(ps.length*k) := by
    induction is with
    | nil => simp
    | cons i is ih =>
      rw [List.flatMap_cons,join_sum,List.length_cons,Nat.succ_mul]
      have := row i ps
      omega
  simpa only [Coverage.cost,Average.weight,range,List.length_ofFn] using all (range n)

def family (n : Nat) := Curve.arc (n := n) (Short.modulus n)

theorem upper (n : Nat) :
    Coverage.cost (family n) (range (count n)) ≤ 4632*n^4 := by
  apply Nat.le_trans (grid_bound (w := family n) _ (fun i j => (bound i j).2))
  rw [range,List.length_ofFn]
  by_cases e : n = 0
  · simp [e]
  have le : count n ≤ 3*n := by unfold count; omega
  have cap : Short.cap n ≤ 193*n := by unfold Short.cap count; omega
  have top : peak n ≤ 4*n*(2*(193*n)) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ cap)
  refine Nat.le_trans (Nat.mul_le_mul_left n (Nat.mul_le_mul le top)) (Nat.le_of_eq ?_)
  rw [show 4632 = 3*4*(2*193) from rfl,show n^4 = n*n*(n*n) by rw [← Nat.pow_two n,← Nat.pow_add]]
  ac_rfl

theorem optimal (n : Nat) :
    Fits (family n) ∧ Coverage.cost (family n) (range (count n)) ≤ 4632*n^4 ∧
      ∀ {P : Type} (w : Fin n → P → Nat) (ps : List P),
        (∀ i j, 0 < w i j) → Fits w → (∀ j, j ∈ ps) → n^4 ≤ 2592*Coverage.cost w ps :=
  ⟨fits (Short.valid _).2.2 (Short.valid _).1,upper n,fun _ ps pos h => lower pos h ps⟩

end JCA.OffsetRun.Coupled

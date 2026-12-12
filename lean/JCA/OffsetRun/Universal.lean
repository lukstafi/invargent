import JCA.OffsetRun.Heavy
import JCA.OffsetRun.Necessity

namespace JCA.OffsetRun.Average
variable {n : Nat}

private theorem element_le (a : Nat) (xs : List Nat) (h : a ∈ xs) : a ≤ xs.sum := by
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp h
  rw [join_sum,List.sum_cons]
  omega

theorem quadratic (rows : Rows n) (rigid : Rigid rows) : n*n ≤ weight rows := by
  have row (i : Fin n) : n ≤ (rows i).sum := by
    apply Nat.le_of_not_lt
    intro h
    have e : (1 : Int) = 0 := by
      refine rigid i (fun j => j.val) (fun _ => 1) ?_
      intro a m
      exact .inl ⟨⟨a,Nat.lt_of_le_of_lt (element_le a _ m) h⟩,rfl⟩
    contradiction
  have all (xs : List (Fin n)) : xs.length*n ≤ (xs.flatMap rows).sum := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.length_cons,Nat.succ_mul,List.flatMap_cons,join_sum]
      have := row i
      omega
  simpa only [weight,Packing.range,List.length_ofFn] using all (Packing.range n)

private theorem enough {l : Nat} (big : 3 ≤ l) (le : n ≤ 2*l+1) :
    2*((n*n+7)/8) < (l+1+1)*l := by
  have h := Nat.mul_le_mul le le
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_assoc,
    Nat.mul_left_comm l 2] at h ⊢
  omega

/-- Port counts and multiplicities are unrestricted. For n ≥ 6 at
    least half the rows carry at least half of n labels of size at least n²/8. -/
theorem quartic (rows : Rows n) (rigid : Rigid rows) : n^4 ≤ 32*weight rows := by
  by_cases big : 6 ≤ n
  · let l := n/2
    let k := n-(l+1)
    let r := (n*n+7)/8
    have h : 2*r < (l+1+1)*l := enough (by omega) (by omega)
    have hi : 0 < r := by have := Nat.mul_le_mul big big; omega
    have cost := heavy (k := k) hi h (by omega) rows rigid
    apply Nat.le_trans _ (Nat.mul_le_mul_left 32 cost)
    have scaled := Nat.mul_le_mul (Nat.mul_le_mul (show n ≤ 2*(n-l) by omega)
      (show n ≤ 2*(k+1) by omega)) (show n*n ≤ 8*r by omega)
    rw [show n^4 = n*n*(n*n) by rw [← Nat.pow_two n,← Nat.pow_add]]
    refine Nat.le_trans scaled (Nat.le_of_eq ?_)
    rw [show 32 = 2*2*8 from rfl]
    ac_rfl
  · have small : n*n ≤ 32 := Nat.le_trans (Nat.mul_le_mul (by omega : n ≤ 5)
      (by omega : n ≤ 5)) (by decide)
    rw [show n^4 = n*n*(n*n) by rw [← Nat.pow_two n,← Nat.pow_add]]
    exact Nat.mul_le_mul small (quadratic rows rigid)

end JCA.OffsetRun.Average

namespace JCA.OffsetRun.Coverage
open Average
variable {n : Nat} {P : Type} (w : Fin n → P → Nat) (ports : List P)

def cost := weight (fun i => ports.map (w i))

/-- Every family that decodes all independent translations has
    fourth-degree total unary length, even with extra ports. -/
theorem lower (all : ∀ j, j ∈ ports) (ok : Covers w) : n^4 ≤ 32*cost w ports := by
  refine quartic _ ?_
  intro i Z Y hit
  symm
  refine ok i 0 Z Y ?_
  intro j
  rcases hit (w i j) (List.mem_map.mpr ⟨j,all j,rfl⟩) with h|⟨x,b,m,e⟩
  · exact .inl (by simpa using h)
  · obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
    exact .inr ⟨x,u,by simpa using e⟩

end JCA.OffsetRun.Coverage

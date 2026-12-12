import JCA.OffsetRun.CurveCover
import JCA.OffsetRun.Dial

namespace JCA.OffsetRun.Coupled
open Offsets Curve
variable {n p : Nat}

/-- Use the positive abscissas for the explicit ports. An auxiliary
    value at Y x supplies the missing zero point of that curve. -/
def Fits {P : Type} (w : Fin n → P → Nat) :=
  ∀ (i : Fin n) (z : Int) (Y : Fin n → Int),
    (∀ j, (∃ x, z + w i j = Y x) ∨ ∃ x u, z + w i j = Y x + w x u) → z = Y i

theorem fits (hp : Primes.Prime p) (big : count n < p) : Fits (arc (n := n) p) := by
  intro i z Y all
  apply Classical.byContradiction
  intro miss
  let V (x : Fin n) (j : Port n) := ∃ u : Nat, u < p ∧
    z + Curve.mark p (i.val+1) (j.val+1) = Y x + Curve.mark p (x.val+1) u
  apply Curve.pigeonhole (n := 0) (r := n) (m := count n) (by unfold count; omega)
    (fun _ _ => False) V (by simp) _ _
  · rintro x a b c ⟨u,su,hu⟩ ⟨v,_,hv⟩ ⟨w,_,hw⟩ ab ac bc
    have odd : 2 < p := by unfold count at big; have := i.isLt; omega
    have low (x : Fin n) : x.val+1 < p := by unfold count at big; have := x.isLt; omega
    have high (j : Port n) : j.val+1 < p := Nat.lt_of_le_of_lt j.isLt big
    obtain ⟨e,f⟩ := Curve.three hp odd (show 0 < i.val+1 by omega) (low i) (low x)
      (high a) (high b) (high c) su
      (fun h => ab (Fin.ext (Nat.succ.inj h))) (fun h => ac (Fin.ext (Nat.succ.inj h)))
      (fun h => bc (Fin.ext (Nat.succ.inj h))) (v := v) (w := w) (by omega) (by omega)
    obtain rfl : i = x := Fin.ext (Nat.succ.inj e)
    subst u
    exact miss (by omega)
  · intro j
    right
    rcases all j with ⟨x,h⟩|⟨x,u,h⟩
    · refine ⟨x,0,by omega,?_⟩
      simp only [Curve.mark,Nat.zero_mul,Nat.mul_zero,Nat.zero_mod,Nat.add_zero]
      unfold arc at h
      omega
    · refine ⟨x,u.val+1,Nat.lt_of_le_of_lt u.isLt big,?_⟩
      unfold arc at h
      unfold Curve.mark
      omega

def peak (n : Nat) := (count n + 1)*(2*Short.cap n)

theorem bound (i : Fin n) (j : Port n) :
    0 < arc (Short.modulus n) i j ∧ arc (Short.modulus n) i j ≤ peak n := by
  obtain ⟨big,le,_⟩ := Short.valid n
  have h : 0 < Short.modulus n := by omega
  have low := Nat.mod_lt ((i.val+1)*((j.val+1)*(j.val+1))) h
  have k := Nat.mul_le_mul_right (2*Short.modulus n) (show j.val+1 ≤ count n from j.isLt)
  have a := Nat.mul_le_mul_left (count n+1) (Nat.mul_le_mul_left 2 le)
  have z := Nat.mul_pos (show 0 < j.val+1 by omega) (show 0 < 2*Short.modulus n by omega)
  rw [Nat.succ_mul] at a
  unfold peak arc
  omega

def plan : Plan where
  key n := .coupled (Short.modulus n)
  limit := peak
  setup n := Primes.searchCost (count n) + 3
  prepare n :=
    let t := Primes.search (count n)
    ⟨.coupled t.result,t.ticks+3,congrArg Key.coupled t.correct,Nat.add_le_add_right t.bound _⟩
  le i j := (bound i j).2

end JCA.OffsetRun.Coupled

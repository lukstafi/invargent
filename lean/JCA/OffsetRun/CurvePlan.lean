import JCA.OffsetRun.CurveCover
import JCA.OffsetRun.Dial

namespace JCA.OffsetRun.Curve
open Offsets
variable {n r p : Nat}

def peak (n : Nat) := count n * (2*Short.cap n)

theorem bound (i : Fin n) (j : Port n) : grid (Short.modulus n) i j ≤ peak n := by
  obtain ⟨big,le,hp⟩ := Short.valid n
  have h : 0 < Short.modulus n := Nat.lt_trans (by decide) hp.1
  have low := Nat.mod_lt ((group n i.val + 1) * (j.val*j.val)) h
  have k := Nat.mul_le_mul_right (2*Short.modulus n) j.isLt
  rw [Nat.succ_mul] at k
  have top := Nat.mul_le_mul_left (count n) (Nat.mul_le_mul_left 2 le)
  unfold peak grid mark
  omega

def plan : Plan where
  key n := .curve (Short.modulus n)
  limit := peak
  setup n := Primes.searchCost (count n) + 3
  prepare n :=
    let t := Primes.search (count n)
    ⟨.curve t.result,t.ticks+3,congrArg Key.curve t.correct,Nat.add_le_add_right t.bound _⟩
  le := bound

def source (size : n = 2*r) (i : Fin n) : Fin r :=
  ⟨group n i.val,by have := i.isLt; unfold group; split <;> omega⟩

theorem transfer (size : n = 2*r) (hp : Primes.Prime p) (big : count n < p)
    (i : Fin n) (z : Int) (Z Y : Fin n → Int)
    (same : ∀ j, r ≤ j.val → Y j = Y ⟨0,Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩)
    (all : ∀ j, (∃ x, z + grid p i j = Z x) ∨ ∃ x u, z + grid p i j = Y x + grid p x u) :
    z = Y i := by
  let f : Fin r → Fin n := Fin.castLE (by omega)
  have back (x : Fin n) : Y (f (source size x)) = Y x := by
    by_cases h : 2*x.val < n
    · have e : f (source size x) = x := Fin.ext (if_pos h)
      rw [e]
    · rw [same x (by omega)]
      exact congrArg Y (Fin.ext (if_neg h))
  rw [← back i]
  refine detect (n := n) (m := count n) (by unfold count; omega) hp big
    (source size i) z Z (Y ∘ f) ?_
  intro j
  rcases all j with h | ⟨x,u,e⟩
  · exact .inl h
  · right
    refine ⟨source size x,u,?_⟩
    rw [Function.comp_apply,back]
    exact e

end JCA.OffsetRun.Curve

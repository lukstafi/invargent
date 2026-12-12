import JCA.PairRun.Mass
import JCA.PairRun.Work

namespace JCA.PairRun
open PairWords (extent)
open Words (Signature Letter Gate System)
open GroupRun (stride stride_mono)
variable {S A : Type} {rank : S → Nat} {m : Nat}
    (s : Signature rank) (b : Letter rank) (f : A → Nat)
    (d : Nat) (le : ∀ a, f a ≤ d)

/-- The dimension, two row identifiers and all three port families.
    The gate comparisons are accounted for separately. -/
def overhead (n : Nat) :=
  2*count n + 2 + n*(stride n*(stride n+2*n+16))

private theorem combine (n w : Nat) :
    n*(w*3) + n*(w*(n+4)) + n*(w*(w+n+9)) = n*(w*(w+2*n+16)) := by
  simp only [← Nat.mul_add]
  congr 2
  omega

theorem overhead_mono {n k : Nat} (h : n ≤ k) : overhead n ≤ overhead k := by
  simp only [overhead,count]
  repeat' first
    | exact h
    | exact stride_mono h
    | exact Nat.le_refl _
    | apply Nat.add_le_add
    | apply Nat.mul_le_mul

def space (l : Nat) := overhead (groups l) + 3*l*(4*l+23)

include le in
theorem build_size (alphabet : List S) (ls : List (Gate A (Fin m))) :
    (build s b f ls).size alphabet ≤ alphabet.length + overhead (extent m ls.length) +
      ls.length*(d+ls.length+23) := by
  let n := extent m ls.length
  have u := meet_mass (rank := rank) n
  have v := pins_mass s b n
  have w := sample_mass s b f ls.get d le
  have sum := combine n (stride n)
  rw [packet_mass]
  simp only [build,mass_indexed,overhead]
  unfold n at *
  omega

include le in
theorem compile_size (alphabet : List S) (es : System A (Fin m)) :
    (compile s b f es).size alphabet ≤ alphabet.length + space (Direct.cells es + d) := by
  apply Nat.le_trans (build_size s b f d le alphabet _)
  rw [space,← Nat.add_assoc]
  apply Nat.add_le_add (Nat.add_le_add_left (overhead_mono ?_) _) (Nat.mul_le_mul ?_ ?_)
  all_goals
    simp only [Offsets.program,List.length_map,Words.Normalize.gate_count,groups,extent,Direct.cells]
    omega

open Polynomial in
def spaceGrowth : Growth space := by
  let n := plus (times (constant 15) linear) (constant 1)
  let w := times n (plus n (constant 2))
  let twice {g} (z : Growth g) := times (constant 2) z
  let slots := plus (twice n) (twice (times n w))
  let body := plus (plus w (twice n)) (constant 16)
  let rows := plus (plus (twice slots) (constant 2)) (times n (times w body))
  let gates := times (times (constant 3) linear) (plus (times (constant 4) linear) (constant 23))
  exact plus rows gates

set_option maxRecDepth 4096 in
theorem space_degree (l : Nat) : space l ≤ space 1 * (l+1)^5 := spaceGrowth.le l

end JCA.PairRun

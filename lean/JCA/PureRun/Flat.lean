import JCA.PureRun.Writer

namespace JCA.PureRun.Flat
open GroundPin renaming Alphabet → Kit
open Partition (Instance)
variable {S : Type} {rank : S → Nat} (A : Kit rank) {R : Instance} (promise : R.Three)
include promise

theorem work : cost (rank A.g) R.groups R.capacity (weights R) ≤
    (100+50*rank A.g)*(unary R+1)^2 := by
  have mass : (packet R).labels.sum ≤ 10*(unary R+1)^2 := by
    apply Nat.le_trans (sum_upper promise)
    rw [show 10 = 2*5 from rfl,Nat.pow_two,Nat.mul_mul_mul_comm 2 5]
    exact Nat.mul_le_mul (by omega) (by omega)
  have listSize : (packet R).labels.length = 2*unary R+1 := width promise
  have h := Nat.mul_le_mul_right (stepCost (rank A.g)) mass
  rw [Nat.mul_right_comm 10] at h
  change Meter.cost _ _ _ + writeCost _ (packet R) + 1 ≤ _
  rw [writeCost,lineCost,listSize,show 100+50*rank A.g =
    50+10*stepCost (rank A.g) by unfold stepCost; omega,Nat.add_mul 50]
  have e := effort promise
  have small : 49*unary R+39 ≤ 50*(unary R+1)^2 := by
    simp only [Nat.pow_two,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
    omega
  omega

/-- The full output count agrees with the numbered tree representation.
    Each additional spine step contributes at least one tick per symbol. -/
theorem pay :
    (encode A (packet R)).cells ≤ cost (rank A.g) R.groups R.capacity (weights R) := by
  change _ ≤ Meter.cost _ _ _ + writeCost _ (packet R) + 1
  rw [cells_eq,Packet.exact_written,cost_eq,writeCost,lineCost]
  have mass := Nat.mul_le_mul_left (packet R).labels.sum
    (show rank A.g ≤ stepCost (rank A.g) by unfold stepCost; omega)
  have slots := cells promise
  rw [unary_eq] at slots
  omega

theorem measured :
    let out := run A R.groups R.capacity (weights R)
    (out.result.Yes rank ↔ R.Triples) ∧
    unary R ^ 2 * rank A.g ≤ 9*out.result.cells ∧
    out.result.cells ≤ (10+10*rank A.g)*(unary R+1)^2 ∧
    out.result.cells ≤ out.ticks ∧
    out.ticks ≤ (100+50*rank A.g)*(unary R+1)^2 := by
  intro out
  rw [show out.result = encode A (packet R) from out.correct,
    show out.ticks = _ from exact_ticks A R.groups R.capacity (weights R)]
  refine ⟨(correct A _ (valid R)).trans (reduction R A promise),?_,?_,pay A promise,work A promise⟩
  · rw [cells_eq]
    exact written_lower A promise
  · rw [cells_eq]
    exact written_degree A promise

end JCA.PureRun.Flat

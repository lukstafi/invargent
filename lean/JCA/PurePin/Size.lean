import JCA.PurePin.Reduction

namespace JCA.PurePin
open Pattern Partition LinearExamples
open GroundPin renaming Alphabet → Kit
variable {S H : Type} {rank : S → Nat}

namespace Blocks
open Port Polynomial
variable {R : Instance} (promise : R.Three) (A : Kit rank)

/-- Count one unit per coordinate, equation, example and written
    term node. Both sides of every equation are individual variables. -/
def cost (R : Instance) (A : Kit rank) := (ports R).length +
  3*((D R).length + (C R).length) + 1 + weight (ports R) (sample A (h R))

def scale (R : Instance) := GroundPin.cost R

include promise

theorem positions (x : Port R) : h R x ≤ 8 * (scale R + 1) := by
  have b : R.groups * R.capacity + R.items = scale R := by
    rw [scale,GroundPin.cost,R.total]
  have n := promise.number
  have item (t : R.Token) : t.pos.val < R.groups * R.capacity := by
    have := in_sum (xs := (names R.items).map R.weight)
      (List.mem_map.mpr ⟨t.row,mem_names _,rfl⟩)
    rw [R.total] at this
    exact Nat.lt_of_lt_of_le t.pos.isLt this
  have bound (i : R.Input) : atPort R i ≤ 8 * (scale R + 1) := by
    have ge : R.capacity ≤ R.groups * R.capacity :=
      Nat.le_trans (by simp) (Nat.mul_le_mul_right R.capacity
        (Nat.lt_of_le_of_lt (Nat.zero_le _) i.row.isLt))
    have high := (window R i).2
    simp only [margin,stride,Nat.succ_mul,Nat.mul_add,Nat.mul_one] at high
    omega
  cases x with
  | target i => exact bound i
  | right j => exact bound ⟨j,0⟩
  | tip t => have := item t; rw [h]; omega
  | _ => exact Nat.zero_le _

def poly (r z : Nat) := 2*(z+1) + 3*(z+z) + 1 + 2*(z+1)*(1+8*(z+1)*r)

theorem estimate : cost R A ≤ poly (rank A.g) (scale R) := by
  have n := promise.number
  have e : scale R = R.groups * R.capacity + R.items := by
    rw [scale,GroundPin.cost,R.total]
  have dim := size R
  have len : (ports R).length ≤ 2*(scale R+1) := by omega
  have eq : (D R).length + (C R).length ≤ scale R + scale R := by
    rw [dim.2.1,dim.2.2,Nat.mul_succ]
    omega
  have le : weight (ports R) (sample A (h R)) ≤
      2*(scale R+1)*(1+8*(scale R+1)*rank A.g) := by
    apply Nat.le_trans (LinearExamples.total _ _ (fun _ => 1+8*(scale R+1)*rank A.g)
      (fun x => ?_))
    · rw [constant_sum]
      exact Nat.mul_le_mul_right _ len
    · rw [sample,Colouring.size_lift,GroundPin.spine_size]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (positions promise _)) _
  exact Nat.add_le_add (Nat.succ_le_succ (Nat.add_le_add len (Nat.mul_le_mul_left 3 eq))) le

theorem quadratic : cost R A ≤ (15 + 64*rank A.g) * (scale R+1)^2 := by
  let g : Growth (poly (rank A.g)) := by
    change Growth (fun z => poly (rank A.g) z)
    unfold poly
    repeat' first | exact linear | exact constant _ | apply plus | apply times
  have e : poly (rank A.g) 1 = 15 + 64*rank A.g := by simp [poly]; omega
  rw [← e]
  exact Nat.le_trans (estimate promise A) (g.le _)

end Blocks

end JCA.PurePin

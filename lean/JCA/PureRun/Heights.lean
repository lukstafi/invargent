import JCA.PureRun.Run

namespace JCA.PureRun
open Partition (Instance constant_sum)
open PurePin.Blocks (Port h margin stride atPort)
open GroundPin (sum_append)

def peak : List Nat → Nat
  | [] => 0
  | a::xs => max a (peak xs)

theorem le_peak {i : Nat} {xs : List Nat} (mem : i ∈ xs) : i ≤ peak xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [peak]
    rcases List.mem_cons.mp mem with rfl|m
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih m) (Nat.le_max_right ..)

theorem peak_le {xs : List Nat} {b : Nat} (h : ∀ i ∈ xs, i ≤ b) : peak xs ≤ b := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [peak]
    exact Nat.max_le.mpr ⟨h x (.head _),ih (fun i hi => h i (.tail _ hi))⟩

theorem sum_le {xs : List Nat} {b : Nat} (h : ∀ i ∈ xs, i ≤ b) : xs.sum ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (_ * b)]
    exact Nat.add_le_add (h _ (.head _)) (ih (fun i hi => h i (.tail _ hi)))

variable {R : Instance}

/-- The last target has highest position, even when an item may
    weigh more than a bin. Empty groups have no targets. -/
def tallest (R : Instance) :=
  if R.groups = 0 then 0 else 2*(R.groups*stride R) + R.capacity

private theorem upper (i : R.Input) : atPort R i ≤ tallest R := by
  have nz : R.groups ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.row.isLt)
  have row := Nat.mul_le_mul_right (stride R) i.row.isLt
  rw [Nat.succ_mul] at row
  have pos := i.pos.isLt
  rw [atPort,PurePin.Blocks.start,margin,Nat.succ_mul,tallest,if_neg nz]
  omega

theorem below (x : Port R) : h R x ≤ tallest R := by
  cases x with
  | hub | left | center => exact Nat.zero_le _
  | target i => exact upper i
  | right j => exact upper ⟨j,0⟩
  | tip t =>
    have item : R.weight t.row ≤ R.groups * R.capacity := by
      rw [←R.total]
      exact in_sum (List.mem_map.mpr ⟨_,Partition.mem_names _,rfl⟩)
    apply Nat.le_trans (Nat.le_trans (show t.pos.val+1 ≤ R.weight t.row from t.pos.isLt) item)
    rw [tallest]
    split
    · rename_i z
      simp [z]
    · simp only [stride,Nat.mul_add,Nat.mul_one]
      omega

theorem attained (R : Instance) : ∃ x, h R x = tallest R := by
  rw [tallest]
  split
  · exact ⟨.hub,rfl⟩
  · rename_i nz
    let j : R.Group := ⟨R.groups-1,by omega⟩
    have row : j.val+1 = R.groups := by unfold j; simp; omega
    have eq := congrArg (· * stride R) row
    simp only [Nat.succ_mul] at eq
    refine ⟨.target ⟨j,⟨R.capacity,Nat.lt_succ_self _⟩⟩,?_⟩
    simp only [h,atPort,PurePin.Blocks.start,margin,Nat.succ_mul]
    omega

theorem peak_eq (R : Instance) : peak (packet R).labels = tallest R := by
  apply Nat.le_antisymm
  · rw [labels_eq]
    apply peak_le
    intro i hi
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
    exact below x
  · obtain ⟨x,hit⟩ := attained R
    apply le_peak
    rw [labels_eq,←hit]
    exact List.mem_map.mpr ⟨x,List.mem_iff_getElem?.mpr ⟨_,inverse R x⟩,rfl⟩

variable (promise : R.Three)
include promise

theorem max_height : peak (packet R).labels ≤ 5*unary R := by
  rw [peak_eq,tallest]
  split
  · exact Nat.zero_le _
  · rename_i nz
    have cap : R.capacity ≤ R.groups * R.capacity := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right R.capacity (Nat.pos_of_ne_zero nz)
    rw [unary_eq,promise.number]
    simp only [stride,Nat.mul_add,Nat.mul_one]
    omega

theorem sum_upper : (packet R).labels.sum ≤ (2*unary R+1)*(5*unary R) := by
  rw [←width promise]
  exact sum_le (fun _ m => Nat.le_trans (le_peak m) (max_height promise))

omit promise in
theorem sum_lower (R : Instance) : R.inputs.length ^ 2 ≤ (packet R).labels.sum := by
  have high (i : R.Input) : R.inputs.length ≤ atPort R i := by
    apply Nat.le_trans _ (PurePin.Blocks.window R i).1
    rw [R.counts.1,margin,Nat.succ_mul]
    exact Nat.le_add_right_of_le (Nat.mul_le_mul_left _ (by unfold stride; omega))
  have many := LinearExamples.total R.inputs (fun _ => R.inputs.length) (atPort R) high
  rw [constant_sum,←Nat.pow_two] at many
  rw [Packet.labels,List.sum_cons,Nat.zero_add,heights_eq,tail,List.map_append,List.map_map,
    sum_append]
  exact Nat.le_add_right_of_le many

theorem quadratic : unary R ^ 2 ≤ 9*(packet R).labels.sum := by
  have le : unary R ≤ 3*R.inputs.length := by
    rw [unary_eq,promise.number,R.counts.1,Nat.mul_succ]
    omega
  apply Nat.le_trans (Nat.pow_le_pow_left le 2)
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (sum_lower R)

end JCA.PureRun

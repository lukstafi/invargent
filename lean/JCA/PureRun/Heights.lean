import JCA.PureRun.Run

namespace JCA.PureRun
open Partition (Instance names_size constant_sum)
open PurePin.Blocks (Port h margin stride atPort start_lo)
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

variable {R : Instance} (promise : R.Three)
include promise

private theorem upper (i : R.Input) : atPort R i ≤ 5*unary R := by
  have m : 1 ≤ R.groups := Nat.le_trans (Nat.succ_pos _) i.row.isLt
  have cap : R.capacity ≤ R.groups * R.capacity := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right R.capacity m
  have row := Nat.mul_le_mul_right (stride R) i.row.isLt
  rw [Nat.succ_mul] at row
  have pos := i.pos.isLt
  rw [atPort,PurePin.Blocks.start,margin,Nat.succ_mul,unary_eq,promise.number]
  simp only [stride,Nat.mul_add,Nat.mul_one] at row ⊢
  omega

theorem label_bound (x : Port R) : h R x ≤ 5*unary R := by
  cases x with
  | hub | left | center => exact Nat.zero_le _
  | target i => exact upper promise i
  | right j => exact upper promise ⟨j,0⟩
  | tip t =>
    have nz := t.row.isLt
    have m : 1 ≤ R.groups := by have := promise.number; omega
    have cap : R.capacity ≤ R.groups * R.capacity := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right R.capacity m
    have := (promise.range t.row).2
    have := t.pos.isLt
    rw [h,unary_eq]
    omega

theorem max_height : peak (packet R).labels ≤ 5*unary R := by
  rw [labels_eq]
  apply peak_le
  intro i hi
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
  exact label_bound promise x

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

import JCA.OffsetRun.Moments
import JCA.OffsetRun.Size

namespace JCA.OffsetRun
open Offsets
open GroupRun (mass fee mass_cons mass_append)
variable {S X Y A : Type} {rank : S → Nat} {n m k : Nat}

theorem map_fee (xs : List X) (f : X → Eqn rank Y) :
    mass (xs.map f) = (xs.map (fun x => fee (f x))).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,mass_cons,ih,List.map_cons,List.sum_cons]

theorem fee_base (xs : List X) (g : X → Nat) :
    (xs.map fun x => 3 + g x).sum = 3*xs.length + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,List.length_cons]; omega

theorem grid_fee (f : Fin n → Port n → Eqn rank Y) (g : Fin n → Port n → Nat)
    (h : ∀ i j, fee (f i j) = 3 + g i j) :
    mass (grid f) = 3*span n + (grid g).sum := by
  suffices ∀ is : List (Fin n),
      mass (is.flatMap fun i => (LowerRun.indices (count n)).map (f i)) =
        3*(is.length*count n) + (is.flatMap fun i => (LowerRun.indices (count n)).map (g i)).sum by
    simpa only [LowerRun.indices_length,grid,span] using this (LowerRun.indices n)
  intro is
  induction is with
  | nil => simp [mass,Colouring.written]
  | cons i is ih =>
    rw [List.flatMap_cons,mass_append,map_fee,ih,List.flatMap_cons,join_sum,List.length_cons,Nat.succ_mul is.length]
    simp only [h,fee_base,LowerRun.indices_length]
    omega

theorem grid_zero (n : Nat) : (grid (n := n) (fun _ _ => 0)).sum = 0 := by
  suffices ∀ is : List (Fin n),
      (is.flatMap fun _ => (LowerRun.indices (count n)).map (fun _ => 0)).sum = 0 from this _
  intro is
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.flatMap_cons,join_sum,ih,Nat.add_zero]
    generalize LowerRun.indices (count n) = xs
    induction xs <;> simp_all

variable (s : Words.Signature rank)

theorem meet_eq (n : Nat) : mass (meet rank n) = 3*span n := by
  rw [meet,grid_fee _ (fun _ _ => 0) (by intros; rfl),grid_zero,Nat.add_zero]

theorem pins_eq (n : Nat) : mass (pins s n) = 3*span n := by
  rw [pins,grid_fee _ (fun _ _ => 0) ?_,grid_zero,Nat.add_zero]
  simp [fee,Colouring.size,Words.base_size]

theorem up_eq (n : Nat) : mass (up s n) = 3*span n + tagSum (span n) := by
  rw [up,upBy,grid_fee _ tag ?_,grid_sum]
  intro i j
  simp only [fee,spell_size,power,List.length_replicate,Colouring.size]
  omega

theorem down_eq (n : Nat) : mass (down s n) = 3*span n + tagSum (span n) := by
  rw [down,downBy,grid_fee _ tag ?_,grid_sum]
  intro i j
  simp only [fee,spell_size,power,List.length_replicate,Colouring.size]
  omega

end JCA.OffsetRun

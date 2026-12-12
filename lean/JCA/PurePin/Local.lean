import JCA.PurePin.Decode

namespace JCA.PurePin
open Pattern Partition LinearExamples
open GroundPin renaming Alphabet → Kit
variable {S H : Type} {rank : S → Nat}

namespace Blocks
open Port
variable {R : Instance} (s : Port R → Nat) (j : R.Group)

def origin := s hub + start R j
def interior := (names R.capacity).map fun k => origin s j + k.val + 1

theorem interior_nd : (interior s j).Nodup := by
  apply nd_map (names_nd _)
  exact fun _ _ eq => Fin.ext (Nat.add_left_cancel (Nat.succ.inj eq))

theorem outside (k : R.Group) : origin s k ∉ interior s j := by
  intro m
  obtain ⟨i,_,eq⟩ := List.mem_map.mp m
  have e : point s ⟨j,i.succ⟩ = point s ⟨k,0⟩ := by
    simp only [point,atPort,Fin.val_succ,Fin.val_zero,Nat.add_zero]
    unfold origin at eq
    omega
  have h := injective R (Nat.add_left_cancel e)
  cases h

theorem hub_out : s hub ∉ interior s j := by
  intro m
  obtain ⟨i,_,eq⟩ := List.mem_map.mp m
  unfold origin at eq
  omega

theorem group_only {u : R.Input} (lt : u.row ≠ j) : point s u ∉ interior s j := by
  intro m
  obtain ⟨i,_,eq⟩ := List.mem_map.mp m
  have e : point s ⟨j,i.succ⟩ = point s u := by
    change s hub + (start R j + (i.val+1)) = _
    rw [← eq,origin,Nat.add_assoc,Nat.add_assoc]
  exact lt (congrArg Slot.row (injective R (Nat.add_left_cancel e))).symm

def restrict (p : Nat → Bool) (x : Nat) :=
  if x ∈ interior s j then p x else p (origin s j)

theorem inside (p : Nat → Bool) {u : R.Input} (eq : u.row = j) :
    restrict s j p (point s u) = p (point s u) := by
  obtain ⟨k,i⟩ := u
  change k = j at eq
  subst k
  cases i using Fin.cases with
  | zero =>
    change restrict s j p (origin s j) = _
    rw [restrict,if_neg (outside s j j)]
    rfl
  | succ i =>
    apply if_pos
    exact List.mem_map.mpr ⟨i,mem_names _,by
      change s hub + start R j + i.val + 1 = s hub + (start R j + (i.val+1))
      omega⟩

end Blocks

end JCA.PurePin

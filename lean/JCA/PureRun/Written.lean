import JCA.PureRun.Heights

namespace JCA.PureRun
open Partition (Instance names names_size constant_sum)
open GroundPin renaming Alphabet → Kit
open LinearExamples
variable {S : Type} {rank : S → Nat} (A : Kit rank)

namespace Packet
variable (p : Packet)

def written := Colouring.total p.width (p.D rank) (p.C rank) + 1 +
  weight (names p.width) (p.exampleAt A)

theorem height_list : (names p.width).map p.height = p.labels := by
  apply List.ext_getElem
  · simp [width]
  · intro i _ _
    simp only [names,height,List.get_eq_getElem,List.getElem_map,List.getElem_ofFn,id_eq]

private theorem total (xs : List Nat) (r : Nat) :
    (xs.map (fun i => 1 + i*r)).sum = xs.length + xs.sum*r := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih,List.length_cons,List.sum_cons,Nat.add_mul]
    omega

theorem volume : weight (names p.width) (p.exampleAt A) =
    p.width + p.labels.sum * rank A.g := by
  simp only [weight,exampleAt,PurePin.sample,Colouring.size_lift,GroundPin.spine_size]
  have e := total ((names p.width).map p.height) (rank A.g)
  rw [p.height_list] at e
  conv => lhs; change ((names p.width).map ((fun i => 1 + i*rank A.g) ∘ p.height)).sum
  rw [←List.map_map,p.height_list]
  exact e

private theorem letters (rank : S → Nat) (es : PurePin.Edges (Fin p.width)) :
    Colouring.written (PurePin.terms rank es) = es.length*2 := by
  simp [Colouring.written,PurePin.terms,Function.comp_def,Colouring.size,constant_sum]

theorem exact_written : written A p = p.cells + p.labels.sum * rank A.g := by
  rw [written,volume,D,C,Colouring.total,letters,letters,cells]
  simp only [PurePin.terms,pre,post,List.length_map]
  omega

end Packet

variable {R : Instance} (promise : R.Three)
include promise

theorem written_bound :
    Packet.written A (packet R) ≤ 10*unary R + 3 + (2*unary R+1)*(5*unary R)*rank A.g := by
  rw [Packet.exact_written]
  exact Nat.add_le_add (cells promise) (Nat.mul_le_mul_right _ (sum_upper promise))

theorem written_degree :
    Packet.written A (packet R) ≤ (10+10*rank A.g)*(unary R+1)^2 := by
  apply Nat.le_trans (written_bound A promise)
  rw [Nat.add_mul 10 (10*_),Nat.mul_right_comm 10 (rank A.g)]
  apply Nat.add_le_add
  · simp only [Nat.pow_two,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
    omega
  · apply Nat.mul_le_mul_right
    rw [show 10 = 2*5 from rfl,Nat.pow_two,Nat.mul_mul_mul_comm 2 5]
    exact Nat.mul_le_mul (by omega) (by omega)

theorem written_lower : unary R ^ 2 * rank A.g ≤ 9 * Packet.written A (packet R) := by
  have lo := Nat.mul_le_mul_right (rank A.g) (quadratic promise)
  rw [Nat.mul_assoc] at lo
  rw [Packet.exact_written]
  omega

end JCA.PureRun

import JCA.GroundPin.Sizes
import JCA.Polynomial

namespace JCA.GroundPin
open Pattern Partition LinearExamples
variable {S H : Type} {rank : S → Nat}

variable (A : Alphabet rank) (R : Instance)

def mass := R.groups * R.capacity

theorem sum_append (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs <;> simp_all [Nat.add_assoc]

theorem paired :
    Colouring.written (D A R) + Colouring.written (C A R) +
      weight (ports R) (sample A R) =
    mass R * (5 + (limit R + 1) * rank A.g) + mass R * 2 + mass R + R.items +
    (R.tokens.map fun t => 1 + signal R t * rank A.g).sum := by
  have pair (s : R.Step) :
      1 + (1 + target R s * rank A.g) + (1 + mark R s * rank A.g) =
      3 + (limit R + 1) * rank A.g := by
    have eq : target R s + mark R s = limit R + 1 := by
      have := below R s
      unfold target mark at *
      omega
    rw [← eq,Nat.add_mul]
    omega
  have same := congrArg (fun f : R.Step → Nat => (R.steps.map f).sum) (funext pair)
  dsimp only at same
  rw [sum_add,constant_sum,R.counts.2.2.2] at same
  simp only [Colouring.written,D,C,weight,ports,List.map_append,List.map_map,
    Function.comp_def,Colouring.size_lift,Colouring.size,sample,high,spine_size,
    base_size,sum_append,constant_sum,names_size,R.counts.2.2.2,R.counts.2.2.1,mass]
  rw [show 5 + (limit R + 1)*rank A.g = (3 + (limit R + 1)*rank A.g)+2 by omega,
    Nat.mul_add (R.groups * R.capacity) (3 + (limit R + 1)*rank A.g) 2]
  omega

theorem length_cap (s : R.Token) : signal R s ≤ 3 * mass R := by
  have ht : s.pos.val < R.tokens.length :=
    Nat.lt_of_lt_of_le s.pos.isLt (by
      rw [Instance.tokens,slots_size]
      exact in_sum (List.mem_map.mpr ⟨s.row,mem_names _,rfl⟩))
  rw [R.counts.2.2.1] at ht
  simp only [signal,limit,mass,Nat.mul_add]
  omega

def allowance (a s : Nat) :=
  3*s+s + 2*s + s + (s*(5+(2*s+1)*a)+s*2+s+s+s*(1+3*s*a)) + 1

theorem estimate : size A R ≤ allowance (rank A.g) (mass R + R.items) := by
  have le := LinearExamples.total R.tokens (fun t => 1 + signal R t * rank A.g)
    (fun _ => 1 + 3 * mass R * rank A.g)
    (fun t => Nat.add_le_add_left (Nat.mul_le_mul_right _ (length_cap R t)) 1)
  rw [constant_sum,R.counts.2.2.1] at le
  have p := paired A R
  obtain ⟨len,dl,cl⟩ := dimensions A R
  unfold size
  rw [len,dl,cl]
  have lim : limit R = 2 * mass R := by rw [limit,Nat.mul_add,mass,Nat.two_mul]
  rw [lim] at p
  unfold allowance
  have l : mass R ≤ mass R + R.items := Nat.le_add_right ..
  have gt := Nat.mul_le_mul l (Nat.add_le_add_left (Nat.mul_le_mul_right (rank A.g)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 l) 1)) 5)
  have g := Nat.mul_le_mul l (Nat.add_le_add_left
    (Nat.mul_le_mul_right (rank A.g) (Nat.mul_le_mul_left 3 l)) 1)
  unfold mass at *
  omega

end JCA.GroundPin

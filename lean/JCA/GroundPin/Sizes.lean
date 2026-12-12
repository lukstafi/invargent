import JCA.GroundPin.Converse

namespace JCA.GroundPin
open Pattern Partition LinearExamples
variable {S H : Type} {rank : S → Nat}

variable (A : Alphabet rank) (R : Instance)

theorem base_size : A.base.nodes = 1 := by
  rw [Alphabet.base,Tree.nodes]
  have nil (f : Fin (rank A.a) → Nat) : List.ofFn f = [] :=
    List.eq_nil_of_length_eq_zero (by rw [List.length_ofFn,A.zero])
  rw [nil]; rfl

theorem one_child (n : Nat) (i : Fin n) (k : Nat) :
    (List.ofFn fun j => if j = i then k else 1).sum + 1 = k + n := by
  have eq (j : Fin n) : (if j = i then k else 1) + (if i = j then 1 else 0) =
      1 + (if i = j then 1 else 0) * k := by
    by_cases h : i = j
    · simp [h,Nat.add_comm]
    · simp [h,Ne.symm h]
  have h := congrArg (fun f : Fin n → Nat => ((names n).map f).sum) (funext eq)
  simp only [sum_add,constant_sum,names_size,count_unique (names_nd _) (mem_names _)] at h
  have step (xs : List (Fin n)) :
      (xs.map fun j => (if i = j then 1 else 0) * k).sum =
        (xs.map fun j => if i = j then 1 else 0).sum * k := by
    induction xs <;> simp_all only [List.map_nil,List.sum_nil,Nat.zero_mul,List.map_cons,
      List.sum_cons,Nat.add_mul]
  rw [step,count_unique (names_nd _) (mem_names _),Nat.one_mul,Nat.mul_one,Nat.add_comm n] at h
  simpa only [names,Binary.map_ofFn,id] using h

theorem spine_size (k : Nat) : (A.spine k).nodes = 1 + k * rank A.g := by
  induction k with
  | zero => simpa [Alphabet.spine,Alphabet.tower] using base_size A
  | succ k ih =>
    change (A.wrap (A.spine k)).nodes = _
    rw [Alphabet.wrap,Tree.nodes]
    simp only [apply_ite Tree.nodes,base_size,one_child,ih,Nat.succ_mul,Nat.add_assoc]

def size := (ports R).length + (D A R).length + (C A R).length +
  Colouring.written (D A R) + Colouring.written (C A R) + 1 +
  LinearExamples.weight (ports R) (sample A R)

theorem dimensions :
    (ports R).length = 3*(R.groups*R.capacity) + R.items ∧
    (D A R).length = 2*(R.groups*R.capacity) ∧
    (C A R).length = R.groups*R.capacity := by
  simp only [ports,D,C,List.length_append,List.length_map,names_size,R.counts.2.2.1,
    R.counts.2.2.2]
  simp only [Nat.succ_mul,Nat.zero_mul,Nat.zero_add,Nat.add_assoc,
    Nat.add_comm R.items, and_self]

end JCA.GroundPin

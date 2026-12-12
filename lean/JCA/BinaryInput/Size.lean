import JCA.BinaryInput.Codec

namespace JCA.BinaryInput
open DAG Binary.Signature
variable {n : Nat}

def count : Expr n → Nat
  | .hole _ => 1
  | .node false _ => 1
  | .node true a => count (a first) + count (a second) + 1

def indices : Expr n → Nat
  | .hole x => x.val
  | .node false _ => 0
  | .node true a => indices (a first) + indices (a second)

theorem term_size (p : Expr n) : (pack p).length = 2 * count p + indices p := by
  induction p with
  | hole x =>
    rw [pack_var,List.length_cons,indices,count]
    change (Codec.nat.pack x.val).length + _ = _
    rw [Codec.nat_size]; omega
  | node f a ih =>
    cases f
    · rfl
    · rw [pack_fork,List.length_cons,List.length_cons,List.length_append,
        ih first,ih second,count,indices]
      omega

theorem indices_le (p : Expr n) : indices p ≤ n * count p := by
  induction p with
  | hole x =>
    rw [indices,count,Nat.mul_one]
    exact Nat.le_of_lt x.isLt
  | node f a ih =>
    cases f
    · exact Nat.zero_le _
    · rw [indices,count,Nat.mul_add,Nat.mul_add]
      exact Nat.le_trans (Nat.add_le_add (ih first) (ih second)) (Nat.le_add_right ..)

def terms (P : Question n) : List (Expr n) :=
  [(P.D false).lhs,(P.D false).rhs,(P.C false).lhs,(P.C false).rhs,
   (P.D true).lhs,(P.D true).rhs,(P.C true).lhs,(P.C true).rhs]

def nodes (P : Question n) := ((terms P).map count).sum
def sumIndices (P : Question n) := ((terms P).map indices).sum

theorem layout (P : Question n) :
    codec.pack ⟨n,P⟩ = Codec.nat.pack n ++ (terms P).flatMap pack := by
  change Codec.nat.pack n ++
    (((pack (P.D false).lhs ++ pack (P.D false).rhs) ++
      (pack (P.C false).lhs ++ pack (P.C false).rhs)) ++
     ((pack (P.D true).lhs ++ pack (P.D true).rhs) ++
      (pack (P.C true).lhs ++ pack (P.C true).rhs))) = _
  simp [terms]

theorem list_size (ps : List (Expr n)) :
    (ps.flatMap pack).length = 2 * (ps.map count).sum + (ps.map indices).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons,List.length_append,term_size,ih,List.map_cons,List.map_cons,
      List.sum_cons,List.sum_cons]
    omega

theorem list_bound (ps : List (Expr n)) :
    (ps.map indices).sum ≤ n * (ps.map count).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (indices_le p) ih

/-- The exact number of bits charges two bits per occurrence plus
    the variable's numeric index at each hole. -/
theorem size (P : Question n) :
    (codec.pack ⟨n,P⟩).length = n + 1 + 2 * nodes P + sumIndices P := by
  rw [layout,List.length_append,Codec.nat_size,list_size,← Nat.add_assoc]
  rfl

theorem bounds (P : Question n) :
    n + 1 + 2 * nodes P ≤ (codec.pack ⟨n,P⟩).length ∧
    (codec.pack ⟨n,P⟩).length ≤ n + 1 + (n+2) * nodes P := by
  have h : sumIndices P ≤ n * nodes P := list_bound _
  rw [size,Nat.add_mul]
  omega

theorem quadratic (P : Question n) :
    (codec.pack ⟨n,P⟩).length ≤ (n + nodes P + 2)^2 := by
  apply Nat.le_trans (bounds P).2
  apply Nat.le_trans (m := (n+2) * (nodes P + 1))
  · rw [Nat.mul_add,Nat.mul_one]
    omega
  · rw [Nat.pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)

end JCA.BinaryInput

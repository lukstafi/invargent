import JCA.BinaryCode.Eval
import JCA.RationalCode.Size

/- Occurrence counts on the binary encoding. Charge five punctuation
   nodes to each child to cover the cost of its list cell. -/
namespace JCA.BinaryCode
open RationalReplay
open RationalCode (nodes nodes_node nodes_sub written written_cons scale_sum)

variable {S X Q : Type} {r : S → Nat}

@[simp] theorem atom_size : nodes (syn.atom : Term X) = 1 := rfl

@[simp] theorem fork_size (x y : Term X) :
    nodes (syn.fork x y) = nodes x + nodes y + 1 := by
  change nodes (.node (rank := bit) true (fun i => if i.val = 0 then x else y)) = _
  rw [nodes_node]
  simp [bit,Binary.Signature.arity,List.ofFn_succ]

@[simp] theorem pair_size (x y : Term X) :
    nodes (syn.pair x y) = nodes x + nodes y + 5 := by
  simp [Ops.pair]; omega

@[simp] theorem label_size (k : Nat) : nodes (syn.label k : Term X) = 2*k + 3 := by
  induction k <;> simp [Ops.label, *] <;> omega

@[simp] theorem layer_size (k : Nat) (t : Term X) :
    nodes (syn.layer k t) = nodes t + 2*k + 12 := by
  simp [Ops.layer]; omega

theorem wrap_size {k n m : Nat} (le : k+n ≤ m) (t : Term X) :
    nodes (syn.wrap k n t) ≤ nodes t + n*(2*m+10) := by
  induction n generalizing k with
  | zero => simp [Ops.wrap]
  | succ n ih =>
    have h := ih (k := k+1) (by omega)
    rw [Ops.wrap,layer_size,Nat.succ_mul n]
    omega

theorem pack_size (xs : List (Term X)) :
    nodes (syn.pack xs) = (xs.map fun x => nodes x + 5).sum + 1 := by
  induction xs <;> simp [Ops.pack, *] <;> omega

namespace Code
variable (K : Code r)

def factor := K.size * (2*K.size+10) + 2*K.size + 14

theorem positive : 6 ≤ K.factor := by unfold factor; omega

theorem body_size (f : S) (args : Fin (r f) → Term X) :
    nodes (K.body syn f args) =
      (List.ofFn fun i => nodes (args i) + 5).sum + 2*K.tag f + 9 := by
  simp only [body,pair_size,label_size,pack_size,Binary.map_ofFn]
  omega

private theorem nonterminal (f : S) (args : Fin (r f) → Term X)
    {k n : Nat} (le : k+n ≤ K.size) :
    nodes (syn.wrap k n (K.body syn f args)) + 5 ≤
      (List.ofFn fun i => nodes (args i) + 5).sum + K.factor := by
  have h := wrap_size le (K.body syn f args)
  rw [body_size] at h
  have scale := Nat.mul_le_mul_right (2*K.size+10) (show n ≤ K.size by omega)
  have := K.small f
  unfold factor
  omega

theorem node_size (f : S) (args : Fin (r f) → Term X) :
    nodes (K.node syn f args) + 5 ≤
      (List.ofFn fun i => nodes (args i) + 5).sum + K.factor := by
  unfold node
  split
  · have lt := K.small f
    have h := wrap_size (k := 0) (n := K.tag f) (m := K.size) (by omega) (syn.atom : Term X)
    rw [atom_size] at h
    have := Nat.mul_le_mul_right (2*K.size+10) (Nat.le_of_lt lt)
    unfold factor
    omega
  · exact K.nonterminal _ _ (by omega)

theorem endpoint_size (f g : S) (args : Fin (r f) → Term X) :
    nodes (K.endpoint syn f g args) + 5 ≤
      (List.ofFn fun i => nodes (args i) + 5).sum + K.factor := by
  unfold endpoint
  split
  · rw [atom_size]
    have := K.positive
    omega
  · exact K.nonterminal _ _ (by have := K.small g; omega)

theorem term_size (t : Pattern r X) : nodes (K.term t) + 5 ≤ nodes t * K.factor := by
  induction t with
  | hole =>
    change 6 ≤ 1 * K.factor
    simpa only [Nat.one_mul] using K.positive
  | node f args ih =>
    rw [term,nodes_node,Nat.add_mul,Nat.one_mul]
    exact Nat.le_trans (K.node_size _ _) (Nat.add_le_add_right (scale_sum ih) _)

theorem pin_size (p q : Pin r X) :
    nodes (K.pin p q).term + 5 ≤ nodes p.term * K.factor := by
  rw [pin,asPin_endpoint,Pin.term,nodes_node,Nat.add_mul,Nat.one_mul]
  exact Nat.le_trans (K.endpoint_size _ _ _)
    (Nat.add_le_add_right (scale_sum (fun i => K.term_size (p.args i))) _)

end Code
end JCA.BinaryCode

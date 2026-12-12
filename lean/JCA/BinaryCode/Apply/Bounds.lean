import JCA.BinaryCode.Apply.Size
import JCA.BinaryCode.Apply.Instance

namespace JCA.BinaryCode
open RationalReplay
open RationalCode (nodes nodes_node nodes_sub written written_cons scale_sum)

variable {S X Q Y : Type} {r : S → Nat}

private theorem bound_sub (t : Pattern r X) (σ : X → Pattern r Y)
    (n : Nat) (large : 1 ≤ n) (ok : ∀ x, nodes (σ x) ≤ n) :
    nodes (t.sub σ) ≤ nodes t * n := by
  induction t with
  | hole x =>
    change nodes (σ x) ≤ 1 * n
    rw [Nat.one_mul]
    exact ok x
  | node g args ih =>
    rw [Pattern.sub,nodes_node,nodes_node,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add (scale_sum ih) large

private theorem written_sub (C : Constraint r X) (σ : X → Pattern r Y)
    (n : Nat) (large : 1 ≤ n) (ok : ∀ x, nodes (σ x) ≤ n) :
    written (C.map (Eqn.map σ)) ≤ written C * n := by
  induction C with
  | nil => exact Nat.zero_le _
  | cons e C ih =>
    rw [List.map_cons,written_cons,written_cons,Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add
      (bound_sub e.lhs σ _ large ok) (bound_sub e.rhs σ _ large ok)) ih

private theorem premise_cons (p : Q → Pin r X) (q : Q) (qs : List Q) :
    written (premise (q::qs) p) = 1 + nodes (p q).term + written (premise qs p) := by
  unfold premise equations
  rw [List.map_cons,written_cons]
  simp only [nodes_sub]
  rfl

private theorem inline_cost (p : Q → Pin r X) {q : Q} {qs : List Q} (h : q ∈ qs) :
    nodes (p q).term ≤ written (premise qs p) := by
  induction qs with
  | nil => contradiction
  | cons x xs ih =>
    rw [premise_cons]
    rcases List.mem_cons.mp h with rfl|tail
    · omega
    · have := ih tail
      omega

namespace Code
variable (K : Code r)

theorem map_size (C : Constraint r X) : written (K.map C) ≤ written C * K.factor := by
  unfold map
  induction C with
  | nil => exact Nat.zero_le _
  | cons e C ih =>
    rw [List.map_cons,written_cons,written_cons,Nat.add_mul,Nat.add_mul]
    apply Nat.add_le_add _ ih
    simp only
    have := K.term_size e.lhs
    have := K.term_size e.rhs
    omega

theorem premise_size (qs : List Q) (p q : Q → Pin r X) :
    written (premise qs (K.side p q)) ≤ written (premise qs p) * K.factor := by
  induction qs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [premise_cons,premise_cons,Nat.add_mul,Nat.add_mul,Nat.one_mul]
    apply Nat.add_le_add _ ih
    unfold side
    have := K.pin_size (p x) (q x)
    omega

theorem out_size {qs : List Q} (all : ∀ q, q ∈ qs) (p : Q → Pin r X)
    (C : Constraint r (Q ⊕ X)) :
    written (K.out p C) ≤ written C * (1 + written (premise qs p)) * K.factor := by
  let rename : X → Pattern bit (Q ⊕ X) := Pattern.hole ∘ Sum.inr
  have noCost := written_sub (K.map (inlinePins p C)) rename 1 (Nat.le_refl _)
    (fun _ => Nat.le_refl _)
  rw [Nat.mul_one] at noCost
  apply Nat.le_trans noCost
  apply Nat.le_trans (K.map_size _)
  apply Nat.mul_le_mul_right
  apply written_sub _ _ _ (by omega)
  rintro (q | x)
  · exact Nat.le_trans (inline_cost p (all q)) (Nat.le_add_left _ _)
  · change 1 ≤ 1 + _
    omega

theorem packed_premise_size (A : RationalWire.Alphabet bit)
    (qs : List Q) (p q : Q → Pin r X) :
    let e := A.pack (premise qs (K.side p q))
    nodes e.lhs + nodes e.rhs ≤ written (premise qs p) * K.factor + 2*qs.length + 2 := by
  dsimp only
  rw [RationalCode.pack_nodes]
  have len : (premise qs (K.side p q)).length = qs.length := List.length_map _
  rw [len]
  exact Nat.add_le_add_right (Nat.add_le_add_right (K.premise_size _ _ _) _) _

theorem packed_out_size (A : RationalWire.Alphabet bit)
    {qs : List Q} (all : ∀ q, q ∈ qs) (p : Q → Pin r X) (C : Constraint r (Q ⊕ X)) :
    let e := A.pack (K.out p C)
    nodes e.lhs + nodes e.rhs ≤
      written C * (1 + written (premise qs p)) * K.factor + 2*C.length + 2 := by
  dsimp only
  rw [RationalCode.pack_nodes]
  have len : (K.out p C).length = C.length := by simp [out,map,inlinePins]
  rw [len]
  exact Nat.add_le_add_right (Nat.add_le_add_right (K.out_size all p C) _) _

end Code

theorem scheme_factor [DecidableEq X] (xs : Binary.Cover X) :
    (scheme xs).factor =
      let m := 5 + xs.items.length * 384
      m*(2*m+10) + 2*m + 14 := by
  rw [Code.factor,scheme_size]

end JCA.BinaryCode

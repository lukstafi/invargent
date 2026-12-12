import JCA.RationalCode.Compact.Compiler
import JCA.RationalCode.Size

namespace JCA.RationalCode.Compact
open RationalReplay
variable {S X Y Q : Type} {r : S → Nat}

theorem sub_zero (σ : X → Form Y) : syn.zero.sub σ = syn.zero :=
  congrArg (Pattern.node _) (funext fun i => nomatch i)

theorem sub_pair (σ : X → Form Y) (b : Bool) (x y : Form X) :
    (syn.pair b x y).sub σ = syn.pair b (x.sub σ) (y.sub σ) := by
  apply congrArg (Pattern.node (rank := arity) (.bin b))
  funext i
  unfold choose
  split <;> rfl

theorem sub_stack (σ : X → Form Y) (n : Nat) (a : Fin n → Form X) :
    (syn.stack n a).sub σ = syn.stack n (fun i => (a i).sub σ) := by
  induction n with
  | zero => exact sub_zero _
  | succ n ih =>
    rw [Ops.stack,sub_pair,ih,Ops.stack]
    rfl

theorem sub_num (σ : X → Form Y) (n : Nat) : (syn.num n).sub σ = syn.num n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Ops.num,Ops.num.eq_1 (syn (X := Y)) n]
    split
    · exact sub_zero _
    · rw [sub_pair,sub_zero,ih (n/2) (by omega)]

theorem sub_key (σ : X → Form Y) (n : Nat) : (syn.key n).sub σ = syn.key n := by
  rw [Ops.key,Ops.key,sub_pair,sub_zero,sub_num]

theorem term_node (c : Code r) (f : S) (a : Fin (r f) → Pattern r X) :
    c.term (.node f a) = c.node syn f (c.term ∘ a) := by
  change (c.node syn f Pattern.hole).sub (c.term ∘ a) = _
  rw [Code.node,sub_pair,sub_stack,sub_key]
  rfl

theorem pair_size (b : Bool) (x y : Form X) :
    nodes (syn.pair b x y) = nodes x + nodes y + 1 := by
  change nodes (.node (rank := arity) (.bin b) (choose x y)) = _
  rw [nodes_node]
  simp [arity,List.ofFn_succ,choose]

theorem stack_size (n : Nat) (a : Fin n → Form X) :
    nodes (syn.stack n a) = (List.ofFn fun i => nodes (a i) + 1).sum + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Ops.stack,pair_size,ih,List.ofFn_succ,List.sum_cons]
    simp only [Function.comp_def]
    omega

theorem num_size {d n : Nat} (lt : n < 2^d) :
    nodes (syn.num n : Form X) ≤ 2*d + 1 := by
  induction d generalizing n with
  | zero =>
    have e : n = 0 := by omega
    rw [Ops.num,if_pos e]
    exact Nat.le_refl _
  | succ d ih =>
    rw [Nat.pow_succ] at lt
    rw [Ops.num]
    split
    · change 1 ≤ _
      omega
    · rw [pair_size,show nodes (syn.zero : Form X) = 1 from rfl]
      have := ih (n := n / 2) (by omega)
      omega

namespace Code
variable (c : Code r) {d : Nat}

theorem node_size (f : S) (a : Fin (r f) → Form X) (lt : c.tag f < 2^d) :
    nodes (c.node syn f a) + 1 ≤
      (List.ofFn fun i => nodes (a i) + 1).sum + (2*d + 6) := by
  rw [node,pair_size,stack_size,Ops.key,pair_size,
    show nodes (syn.zero : Form X) = 1 from rfl]
  have := num_size (X := X) lt
  omega

theorem term_size (lt : ∀ f, c.tag f < 2^d) (t : Pattern r X) :
    nodes (c.term t) + 1 ≤ nodes t * (2*d + 6) := by
  induction t with
  | hole =>
    change 1 + 1 ≤ 1 * _
    omega
  | node f a ih =>
    rw [term_node,nodes_node,Nat.add_mul,Nat.one_mul]
    exact Nat.le_trans (c.node_size _ _ (lt f)) (Nat.add_le_add_right (scale_sum ih) _)

theorem equations_size (lt : ∀ f, c.tag f < 2^d) (C : Constraint r X) :
    written (c.equations C) + 2 * (c.equations C).length ≤ written C * (2*d + 6) := by
  unfold equations
  induction C with
  | nil => exact Nat.zero_le _
  | cons e C ih =>
    rw [List.map_cons,written_cons,written_cons,Nat.add_mul,Nat.add_mul,List.length_cons]
    simp only
    have := c.term_size lt e.lhs
    have := c.term_size lt e.rhs
    omega

private theorem premise_cons {a : S → Nat} (p : Q → Pin a X) (q : Q) (qs : List Q) :
    written (premise (q::qs) p) = 1 + nodes (p q).term + written (premise qs p) := by
  unfold premise JCA.equations
  rw [List.map_cons,written_cons]
  simp only [nodes_sub]
  rfl

theorem premise_size (lt : ∀ f, c.tag f < 2^d) (qs : List Q) (p : Q → Pin r X) :
    written (premise qs (c.pin ∘ p)) + 2 * qs.length ≤ written (premise qs p) * (2*d + 6) := by
  induction qs with
  | nil => exact Nat.zero_le _
  | cons q qs ih =>
    rw [premise_cons,premise_cons,Nat.add_mul,Nat.add_mul,List.length_cons,Nat.one_mul]
    have h : nodes ((c.pin ∘ p) q).term + 1 ≤ nodes (p q).term * (2*d + 6) :=
      c.term_size lt (p q).term
    omega

end Code

variable [DecidableEq X] (xs : Binary.Cover X)

def depth := (5 + xs.items.length * 384).log2 + 1

def factor := 2 * depth xs + 6

theorem tag_bound (f : RationalTrees.Letter X) : (wire xs).tag f < 2^(depth xs) := by
  have e : 5 + xs.items.length * 384 ≠ 0 := by omega
  exact Nat.lt_trans (number_lt xs f) ((Nat.log2_lt e).mp (Nat.lt_succ_self _))

theorem packed_conclusion (C : RationalWire.System X Y) :
    let e := language.pack ((wire xs).equations C)
    nodes e.lhs + nodes e.rhs ≤ written C * factor xs + 2 := by
  dsimp only
  rw [pack_nodes]
  exact Nat.add_le_add_right ((wire xs).equations_size (tag_bound xs) C) _

theorem packed_premise (qs : List Q) (p : Q → RationalTrees.Pins.Form X Y) :
    let e := language.pack (premise qs ((wire xs).pin ∘ p))
    nodes e.lhs + nodes e.rhs ≤ written (premise qs p) * factor xs + 2 := by
  dsimp only
  rw [pack_nodes,show (premise qs ((wire xs).pin ∘ p)).length = qs.length from List.length_map _]
  exact Nat.add_le_add_right ((wire xs).premise_size (tag_bound xs) qs p) _

end JCA.RationalCode.Compact

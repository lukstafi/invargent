import JCA.RationalCode.Compact.Syntax

namespace JCA.RationalCode.Compact
open RationalReplay
variable {S X Q : Type} {r : S → Nat}

theorem eval_zero (v : X → T) : Rational.eval v syn.zero = tree.zero :=
  congrArg (Rational.Tree.node _) (funext fun i => nomatch i)

theorem eval_pair (v : X → T) (b : Bool) (x y : Form X) :
    Rational.eval v (syn.pair b x y) =
      tree.pair b (Rational.eval v x) (Rational.eval v y) := by
  apply congrArg (Rational.Tree.node (rank := arity) (.bin b))
  funext i
  unfold choose
  split <;> rfl

theorem eval_stack (v : X → T) (n : Nat) (a : Fin n → Form X) :
    Rational.eval v (syn.stack n a) = tree.stack n (Rational.eval v ∘ a) := by
  induction n with
  | zero => exact eval_zero v
  | succ n ih =>
    rw [Ops.stack,eval_pair,ih,Ops.stack]
    rfl

theorem eval_num (v : X → T) (n : Nat) :
    Rational.eval v (syn.num n) = tree.num n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Ops.num,Ops.num.eq_1 tree n]
    split
    · exact eval_zero _
    · rw [eval_pair,eval_zero,ih (n/2) (by omega)]

theorem eval_key (v : X → T) (n : Nat) :
    Rational.eval v (syn.key n) = tree.key n := by
  rw [Ops.key,Ops.key,eval_pair,eval_zero,eval_num]

namespace Code
variable (c : Code r)

theorem eval_template (f : S) (v : Fin (r f) → T) :
    (c.template f).val v = c.node tree f v := by
  change Rational.eval v (c.node syn f Pattern.hole) = _
  rw [node,eval_pair,eval_key,eval_stack]
  rfl

theorem eval_term (v : X → T) (f : S) (a : Fin (r f) → Pattern r X) :
    Rational.eval v (c.term (.node f a)) =
      c.node tree f (fun i => Rational.eval v (c.term (a i))) := by
  change (c.pin ⟨f,a⟩).val v = _
  rw [pin,Pin.val_sub,eval_template]

theorem eval_pin (v : X → T) (p : Pin r X) :
    (c.pin p).val v =
      c.node tree p.head (fun i => Rational.eval v (c.term (p.args i))) :=
  c.eval_term v p.head p.args

noncomputable def encode := BinaryCode.Template.encode c.template

theorem eval_encode (v : X → Rational.Tree r) (t : Pattern r X) :
    Rational.eval (c.encode ∘ v) (c.term t) = c.encode (Rational.eval v t) := by
  induction t with
  | hole => rfl
  | node f a ih =>
    rw [eval_term,funext ih,Rational.eval,encode,BinaryCode.Template.encode_node,eval_template]

theorem encode_port (p : Q → Pin r X) (v : X → Rational.Tree r) :
    c.encode ∘ ports p v = ports (c.pin ∘ p) (c.encode ∘ v) := by
  funext q
  exact (c.eval_encode v (p q).term).symm

theorem encode_generated {l u : Q → Rational.Tree r} {x y : Rational.Tree r}
    (h : Generated l u x y) :
    Generated (c.encode ∘ l) (c.encode ∘ u) (c.encode x) (c.encode y) :=
  BinaryCode.Template.generated c.template
    (fun q => (GeneratedF.slot q).generated) h

end Code
end JCA.RationalCode.Compact

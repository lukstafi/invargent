import JCA.RationalCode.Translate

namespace JCA.RationalCode
open RationalTrees RationalReplay
variable {X Y Q : Type} [DecidableEq X] (xs : Binary.Cover X)

theorem eval_pin (p : Pins.Form X Y) (v : Y → Rational.Tree rank) :
    (pin xs p).val v = Rational.Tree.node (head p.head)
      (children xs numeral p.head (fun i => Rational.eval v (term xs (p.args i)))) := by
  unfold pin Pin.val
  rw [children_map xs digits p.head _ (Rational.eval v)]
  simp only [Function.comp_def,eval_digits]

theorem eval_term (f : Letter X) (a : Fin (arity f) → Pattern arity Y)
    (v : Y → Rational.Tree rank) :
    Rational.eval v (term xs (.node f a)) =
      Rational.Tree.node (head f) (children xs numeral f (fun i => Rational.eval v (term xs (a i)))) :=
  eval_pin xs ⟨f,a⟩ v

theorem eval_encode (t : Pattern (arity (X := X)) Y) (v : Y → T X) :
    Rational.eval (encode xs ∘ v) (term xs t) = encode xs (Rational.eval v t) := by
  induction t with
  | hole => rfl
  | node f a ih =>
    rw [eval_term,Rational.eval,encode_node]
    rw [funext ih]
    rfl

theorem eval_decode (t : Pattern (arity (X := X)) Y) (v : Y → Rational.Tree rank) :
    decode xs (Rational.eval v (term xs t)) = Rational.eval (decode xs ∘ v) t := by
  induction t with
  | hole => rfl
  | node f a ih =>
    rw [eval_term,decode_node,Rational.eval]
    simp only [Function.comp_def,ih]

theorem encode_ports (p : Q → Pins.Form X Y) (v : Y → T X) :
    encode xs ∘ ports p v = ports (pin xs ∘ p) (encode xs ∘ v) := by
  funext q
  simp only [Function.comp_apply,ports,eval_pin,eval_encode]
  exact encode_node xs _ _

theorem decode_ports (p : Q → Pins.Form X Y) (v : Y → Rational.Tree rank) :
    decode xs ∘ ports (pin xs ∘ p) v = ports p (decode xs ∘ v) := by
  funext q
  simp only [Function.comp_apply,ports,eval_pin,decode_node]
  simp only [Pin.val,Function.comp_def,eval_decode]

theorem after_sum {A B C : Type} (f : A → B) (l : Q → A) (r : C → A) :
    f ∘ Sum.elim l r = Sum.elim (f ∘ l) (f ∘ r) := by
  funext i
  cases i <;> rfl

variable {p : Q → Pins.Form X Y} {C : Constraint (arity (X := X)) (Q ⊕ Y)}

theorem encode_row {v : Y → T X} (h : Row p C v) :
    Row (pin xs ∘ p) (equations xs C) (encode xs ∘ v) := by
  simp only [Row,equations,Rational.Holds,List.forall_mem_map,← encode_ports,← after_sum,
    eval_encode]
  exact fun e he => congrArg (encode xs) (h e he)

theorem decode_row {v : Y → Rational.Tree rank}
    (h : Row (pin xs ∘ p) (equations xs C) v) : Row p C (decode xs ∘ v) := by
  intro e he
  have eq := congrArg (decode xs) (h _ (List.mem_map.mpr ⟨e,he,rfl⟩))
  simpa only [eval_decode,after_sum,decode_ports] using eq

end JCA.RationalCode

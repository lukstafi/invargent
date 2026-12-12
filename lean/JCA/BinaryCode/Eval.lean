import JCA.BinaryCode.Syntax

namespace JCA.BinaryCode
open RationalReplay

variable {S X : Type} {r : S → Nat} (v : X → B)

@[simp] theorem eval_atom : Rational.eval v syn.atom = bin.atom := by
  simp only [syn,bin,Rational.eval]
  apply congrArg
  funext i; exact nomatch i

@[simp] theorem eval_fork (l u : Term X) :
    Rational.eval v (syn.fork l u) = bin.fork (Rational.eval v l) (Rational.eval v u) := by
  simp only [syn,bin,Rational.eval]
  apply congrArg
  funext i
  split <;> rfl

@[simp] theorem eval_pair (x y : Term X) :
    Rational.eval v (syn.pair x y) = bin.pair (Rational.eval v x) (Rational.eval v y) := by
  simp [Ops.pair]

@[simp] theorem eval_label (n : Nat) : Rational.eval v (syn.label n) = bin.label n := by
  induction n <;> simp_all [Ops.label]

@[simp] theorem eval_pack (xs : List (Term X)) :
    Rational.eval v (syn.pack xs) = bin.pack (xs.map (Rational.eval v)) := by
  induction xs <;> simp_all [Ops.pack]

@[simp] theorem eval_layer (k : Nat) (t : Term X) :
    Rational.eval v (syn.layer k t) = bin.layer k (Rational.eval v t) := by
  simp [Ops.layer]

@[simp] theorem eval_wrap (k n : Nat) (t : Term X) :
    Rational.eval v (syn.wrap k n t) = bin.wrap k n (Rational.eval v t) := by
  induction n generalizing k <;> simp_all [Ops.wrap]

namespace Code
variable (K : Code r)

theorem eval_body (K : Code r) (v : X → B) (f : S) (args : Fin (r f) → Term X) :
    Rational.eval v (K.body syn f args) =
      K.body bin f (fun i => Rational.eval v (args i)) := by
  simp [body,Binary.map_ofFn]

theorem eval_node (K : Code r) (v : X → B) (f : S) (args : Fin (r f) → Term X) :
    Rational.eval v (K.node syn f args) =
      K.node bin f (fun i => Rational.eval v (args i)) := by
  unfold node
  split <;> simp [eval_body]

theorem eval_ctors (K : Code r) (v : X → B) (f : S) (args : Fin (r f) → Pattern r X) :
    Rational.eval v (K.term (.node f args)) =
      K.node bin f (fun i => Rational.eval v (K.term (args i))) := by
  rw [term,eval_node]

theorem asPin_node (f : S) (args : Fin (r f) → Term X) :
    (asPin (K.node syn f args)).term = K.node syn f args := by
  unfold node
  split
  · cases K.tag f <;> rfl
  · cases K.size <;> rfl

theorem asPin_endpoint (f g : S) (args : Fin (r f) → Term X) :
    (asPin (K.endpoint syn f g args)).term = K.endpoint syn f g args := by
  unfold endpoint
  split
  · rfl
  · cases K.size - K.tag g <;> rfl

theorem pin_val (K : Code r) (p q : Pin r X) (v : X → B) :
    (K.pin p q).val v = K.endpoint bin p.head q.head
      (fun i => Rational.eval v (K.term (p.args i))) := by
  change Rational.eval v (K.pin p q).term = _
  rw [pin,asPin_endpoint]
  unfold endpoint
  split <;> simp [eval_body]

theorem head (p q : Pin r X) :
    (K.pin p q).head = !K.stop p.head := by
  simp only [pin,endpoint]
  split
  · rename_i eq
    rw [eq]; rfl
  · rename_i h
    simp only [Bool.not_eq_true] at h
    rw [h]
    cases K.size - K.tag q.head <;> rfl

end Code
end JCA.BinaryCode

namespace JCA.BinaryCode.Code
open RationalReplay

variable {S Q X : Type} {r : S → Nat} (K : Code r)

/-- Replace each original port in the conclusion by its defining term
    before encoding. A binary port stores a suffix of that term. -/
def inlinePins (l : Q → Pin r X) (C : Constraint r (Q ⊕ X)) :=
  C.map (Eqn.map (Sum.elim (fun q => (l q).term) Pattern.hole))

def out (l : Q → Pin r X) (C : Constraint r (Q ⊕ X)) : Constraint bit (Q ⊕ X) :=
  (K.map (inlinePins l C)).map (Eqn.map (Pattern.hole ∘ Sum.inr))

theorem inline_iff (l : Q → Pin r X) (C : Constraint r (Q ⊕ X)) (v : X → Rational.Tree r) :
    Rational.Holds (inlinePins l C) v ↔ Row l C v := by
  rw [inlinePins,Rational.holds_map,Row]
  have eq : (fun x => Rational.eval v (Sum.elim (fun q => (l q).term) Pattern.hole x)) =
      Sum.elim (ports l v) v := by
    funext x
    cases x <;> rfl
  rw [eq]

theorem out_iff (l u : Q → Pin r X) (C : Constraint r (Q ⊕ X)) (v : X → B) :
    Row (K.side l u) (K.out l C) v ↔ Rational.Holds (K.map (inlinePins l C)) v := by
  rw [Row,out,Rational.holds_map]
  rfl

end JCA.BinaryCode.Code

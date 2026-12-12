import JCA.BinaryCode.Eval
import JCA.BinaryCode.Forward.Template

namespace JCA.BinaryCode.Code
open RationalReplay

variable {S Q X : Type} {r : S → Nat} (K : Code r)

/-- Expand one layer. Children are the parameters of this template. -/
def template : Template r bit :=
  fun f => asPin (K.node syn f Pattern.hole)

noncomputable def encode : Rational.Tree r → B :=
  Template.encode K.template

theorem encode_node (f : S) (args : Fin (r f) → Rational.Tree r) :
    K.encode (.node f args) = K.node bin f (K.encode ∘ args) := by
  rw [encode,Template.encode_node]
  change Rational.eval (K.encode ∘ args) (asPin (K.node syn f Pattern.hole)).term = _
  rw [asPin_node,eval_node]
  rfl

theorem eval_encode (v : X → Rational.Tree r) (t : Pattern r X) :
    Rational.eval (K.encode ∘ v) (K.term t) = K.encode (Rational.eval v t) := by
  induction t with
  | hole => rfl
  | node f args ih =>
    rw [eval_ctors,Rational.eval,encode_node,funext ih]
    rfl

theorem encode_holds {v : X → Rational.Tree r} {C : Constraint r X}
    (h : Rational.Holds C v) : Rational.Holds (K.map C) (K.encode ∘ v) := by
  intro e he
  obtain ⟨a,mem,rfl⟩ := List.mem_map.mp he
  simp only [eval_encode,h a mem]

theorem encode_row {l : Q → Pin r X} (u : Q → Pin r X)
    {C : Constraint r (Q ⊕ X)} {v : X → Rational.Tree r}
    (h : Row l C v) :
    Row (K.side l u) (K.out l C) (K.encode ∘ v) :=
  (K.out_iff l u C _).mpr (K.encode_holds ((inline_iff l C v).mpr h))

end JCA.BinaryCode.Code

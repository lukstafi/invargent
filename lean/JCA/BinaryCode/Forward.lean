import JCA.BinaryCode.Forward.Template
import JCA.BinaryCode.Forward.Context
import JCA.BinaryCode.Forward.Encode
import JCA.BinaryCode.Forward.Wrap

namespace JCA.BinaryCode.Code
open RationalReplay

variable {S Q X : Type} {r : S → Nat}

/-- Every old joint observation yields a joint binary observation.
    Rational cycles may cross constructor boundaries and slot pins. -/
theorem forward (K : Code r) {l u : Q → Pin r X} {C D : Constraint r (Q ⊕ X)}
    (opp : ∀ q, K.stop (l q).head ≠ K.stop (u q).head) (h : Joint l u C D) :
    Joint (K.side l u) (K.side u l) (K.out l C) (K.out u D) := by
  obtain ⟨v,w,first,second,each⟩ := h
  refine ⟨K.encode ∘ v,K.encode ∘ w,K.encode_row u first,K.encode_row l second,?_⟩
  intro x
  exact Template.generated K.template
    (fun q => (K.encode_slot l u v w q (opp q)).generated) (each x)

end JCA.BinaryCode.Code

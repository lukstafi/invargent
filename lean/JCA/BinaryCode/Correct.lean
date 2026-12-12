import JCA.BinaryCode.Forward
import JCA.BinaryCode.Sound

namespace JCA.BinaryCode.Code
open RationalReplay

variable {S X Q : Type} {r : S → Nat}

/-- Reduce a two-row rational pin problem to one binary constructor
    and one constant. Each pin has exactly one stop head, and every
    stop head is nullary. The pair of pinned values separates ports. -/
theorem correct (K : Code r) (a : S) (nullary : r a = 0)
    (qs : List Q) (xs : List X) (allQ : ∀ q, q ∈ qs) (allX : ∀ x, x ∈ xs)
    {l u : Q → Pin r X} {C D : Constraint r (Q ⊕ X)}
    (opp : ∀ q, K.stop (l q).head ≠ K.stop (u q).head)
    (separate : ∀ v w i j, ports l v i = ports l v j → ports u w i = ports u w j → i = j) :
    Answer qs (K.side l u) (K.side u l) (K.out l C) (K.out u D) ↔ Answer qs l u C D := by
  have original (q : Q) : (l q).head ≠ (u q).head := fun h => opp q (congrArg K.stop h)
  rw [answer_iff false rfl qs xs allQ allX (K.heads opp) (K.separate opp separate),
    answer_iff a nullary qs xs allQ allX original separate]
  exact ⟨K.backward opp,K.forward opp⟩

end JCA.BinaryCode.Code

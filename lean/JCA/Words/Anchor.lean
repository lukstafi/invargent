import JCA.Words.Model

namespace JCA.Words.Single
open Pattern
variable {S H X : Type} {rank : S → Nat}
    (s : Signature rank) (P : Wire X → Pattern rank H)

/-- Four single-equation witnesses can replace the two conjunctions.
    Each marker must reach a and must reach g of the other marker. -/
def anchor (b link : Bool) : Eqn rank (Wire X) :=
  ⟨.hole (.marker b),if link then step s.g (.hole (.marker (!b))) else lift s.base⟩

theorem anchor_iff :
    (∀ b link, ∃ g, inst P g ∧ Holds [anchor s b link] g) ↔
      ∀ b, Row.Works s P (.split b) := by
  have plugged (b link : Bool) :
      (∃ g, inst P g ∧ Holds [anchor s b link] g) ↔
      ∃ θ, (P (.marker b)).eval θ =
        if link then next s.g ((P (.marker (!b))).eval θ) else s.base := by
    constructor
    · rintro ⟨_,⟨θ,h⟩,pre⟩
      refine ⟨θ,?_⟩
      cases link <;> simpa [anchor,Holds,Pattern.eval,h] using pre
    · rintro ⟨θ,h⟩
      refine ⟨Row.values P θ,⟨θ,fun _ => rfl⟩,?_⟩
      cases link <;> simpa [anchor,Holds,Pattern.eval,Row.values] using h
  simp only [plugged]
  constructor
  · intro anchors
    have bare (b : Bool) : ∃ p, P (.marker b) = .hole p := by
      obtain ⟨θ,lo⟩ := anchors b false
      obtain ⟨φ,hi⟩ := anchors b true
      cases eq : P (.marker b) with
      | hole p => exact ⟨p,rfl⟩
      | node a args =>
        rw [eq] at lo hi
        exact (s.diff ((Tree.node.inj lo).1.symm.trans (Tree.node.inj hi).1)).elim
    intro b
    obtain ⟨p,hp⟩ := bare b
    obtain ⟨q,hq⟩ := bare (!b)
    have diff : p ≠ q := by
      intro eq
      obtain ⟨θ,h⟩ := anchors b true
      rw [hp,hq,eq] at h
      exact Nat.ne_of_lt (grows s.g (θ q)) (congrArg Tree.nodes h)
    simp [Row.Works,Row.premise,Row.result,Holds,Row.values,hp,hq,Pattern.eval]
    exact Row.realize (m := fun b => if b then q else p) diff _ _
  · intro splits b link
    obtain ⟨m,diff,bare⟩ := Row.markers splits
    have ne : m b ≠ m (!b) := by cases b; exact diff; exact diff.symm
    obtain ⟨θ,lo,hi⟩ := Row.realize (m := fun c => if c then m (!b) else m b)
      ne (if link then s.tip else s.base) s.base
    refine ⟨θ,?_⟩
    change θ (m b) = _ at lo
    change θ (m (!b)) = _ at hi
    simp [bare,Pattern.eval,lo,hi,Signature.tip]

end JCA.Words.Single

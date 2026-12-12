import JCA.BinaryCode.Eval
import JCA.RationalWire.Separate

namespace JCA.BinaryCode
open RationalTrees RationalReplay RationalWire

variable {X Q : Type} {p : Bool → PinsFor X Q}

/-- Every first-phase head is nullary. These are precisely the symbols
    whose encodings end at the atom inside their wrapper chain. -/
theorem first_nullary (f : Letter X) (h : (!Pins.second f) = true) :
    arity f = 0 := by
  cases f <;> simp_all [Pins.second,arity]

theorem ordinary_head (ok : Admissible p) (q : Q) (b : Bool) :
    (p b q).head = .atom ∨ (p b q).head = .fork := by
  have h := Pins.atom_head (ok.atom b (fun _ => atom) q)
  simpa only [Pins.oldHead,ports,Pin.val,Rational.Tree.root,Option.some.injEq] using h

theorem phases (ok : Admissible p) (x : Slots X Q) :
    Pins.second (side p false x).head ≠ Pins.second (side p true x).head := by
  rcases x with q | ⟨m,t⟩
  · change Pins.second (p false q).head ≠ Pins.second (p true q).head
    have ne := ok.head q
    rcases ordinary_head ok q false with a | a <;>
      rcases ordinary_head ok q true with b | b <;> simp_all [Pins.second]
  · change Pins.second (Pins.pin stamp exit false m t).head ≠
      Pins.second (Pins.pin stamp exit true m t).head
    cases h : m.flip <;>
      simp [Pins.pin,swapIf,h,(Pins.sides stamp exit m t).1,(Pins.sides stamp exit m t).2]

variable [DecidableEq X] (xs : Binary.Cover X)

/-- Number the original symbols and all monitor letters in one list.
    The atom is available even when the coordinate set is empty. -/
def scheme : Code (arity (X := X)) where
  symbols := (Pins.letters xs).items
  complete := (Pins.letters xs).complete
  tag := (Pins.letters xs).number
  size := (Pins.letters xs).items.length
  small := (Pins.letters xs).number_lt
  inj := (Pins.letters xs).number_inj
  stop := fun f => !Pins.second f
  nullary := first_nullary
  base := .atom
  base_stop := rfl

theorem scheme_size : (scheme xs).size = 5 + xs.items.length * 384 :=
  Pins.letters_count _

theorem opposite (ok : Admissible p) (x : Slots X Q) :
    (scheme xs).stop (side p false x).head ≠ (scheme xs).stop (side p true x).head := by
  intro eq
  apply phases ok x
  exact Bool.not_inj eq

variable (qs : Binary.Cover Q) (p : Bool → PinsFor X Q)
  (C : Bool → System X (Q ⊕ X))

/-- Two implications over one binary symbol and one constant.
    Conclusions inline each slot before coding its original term. -/
def compile :=
  Answer (RationalWire.roster xs qs).items
    ((scheme xs).side (side p false) (side p true))
    ((scheme xs).side (side p true) (side p false))
    ((scheme xs).out (side p false) (output xs false (C false)))
    ((scheme xs).out (side p true) (output xs true (C true)))

end JCA.BinaryCode

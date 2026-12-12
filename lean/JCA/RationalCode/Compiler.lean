import JCA.RationalCode.Transfer
import JCA.RationalWire.Separate

namespace JCA.RationalCode
open RationalTrees RationalReplay RationalWire
variable {X Q : Type} {p : Bool → PinsFor X Q}

def phase : Symbol → Bool
  | .fork | .tick | .cons => true
  | .payload b | .tag b | .clock b => b
  | _ => false

theorem phase_head (f : Letter X) : phase (head f) = Pins.second f := by
  cases f <;> rfl

theorem base_head (f : Letter X) (a : Fin (arity f) → T X)
    (h : HasAtom (Rational.Tree.node f a)) : f = .atom ∨ f = .fork := by
  generalize e : Rational.Tree.node f a = t at h
  cases h with
  | atom => exact Or.inl (Rational.Tree.node.inj e).1
  | left | right => exact Or.inr (Rational.Tree.node.inj e).1

theorem opposite (ok : Admissible p) (x : Slots X Q) :
    Pins.second (side p false x).head ≠ Pins.second (side p true x).head := by
  rcases x with q | ⟨m,t⟩
  · have h (b : Bool) : (p b q).head = .atom ∨ (p b q).head = .fork :=
      base_head _ _ (ok.atom b (fun _ => atom) q)
    change Pins.second (p false q).head ≠ Pins.second (p true q).head
    have ne := ok.head q
    rcases h false with u | u <;> rcases h true with v | v <;> simp_all [Pins.second]
  · intro he
    change Pins.second (Pins.pin stamp exit false m t).head =
      Pins.second (Pins.pin stamp exit true m t).head at he
    cases k : m.flip <;> simp [Pins.pin,swapIf,k,(Pins.sides stamp exit m t).1,
      (Pins.sides stamp exit m t).2] at he

theorem different (ok : Admissible p) (x : Slots X Q) :
    head (side p false x).head ≠ head (side p true x).head := by
  intro e
  apply opposite ok x
  rw [← phase_head,← phase_head,e]

variable [DecidableEq X] (xs : Binary.Cover X) (qs : Binary.Cover Q)
  (p : Bool → PinsFor X Q) (C : Bool → System X (Q ⊕ X))

def compile :=
  Answer (RationalWire.roster xs qs).items
    (pin xs ∘ side p false) (pin xs ∘ side p true)
    (equations xs (output xs false (C false))) (equations xs (output xs true (C true)))

theorem compile_iff (ok : Admissible p) :
    compile xs qs p C ↔ RationalWire.compile xs qs p C :=
  transfer xs (RationalWire.roster xs qs) (internals xs)
    (different ok) (fun v w => separated v w ok)

end JCA.RationalCode

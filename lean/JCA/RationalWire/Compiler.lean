import JCA.RationalWire.Fill
import JCA.RationalPins.Rosters
import JCA.RationalPins.Syntax
import JCA.RationalReplay

namespace JCA.RationalWire
open RationalTrees RationalReplay
variable {X Q Y : Type}

abbrev System (X Y : Type) := Constraint (arity (X := X)) Y
abbrev PinsFor (X Q : Type) := Q → Pins.Form X X

def checks (xs : Binary.Cover X) :=
  product (Pins.monitors xs) (tests Pins.ports)

def internals (xs : Binary.Cover X) := wires xs (Pins.monitors xs) Pins.ports

def assignment (p : PinsFor X Q) (b : Bool) : Slots X Q → Pins.Form X (Wire X)
  | .inl q => (p q).sub (Pattern.hole ∘ Sum.inl)
  | .inr (m,t) => Pins.pin stamp exit b m t

def liftBase (C : System X (Q ⊕ X)) : System X (Slots X Q ⊕ Wire X) :=
  C.map (Eqn.map (Pattern.hole ∘ Sum.map Sum.inl Sum.inl))

def wiring (xs : Binary.Cover X) (b : Bool) : System X (Slots X Q ⊕ Wire X) :=
  (checks xs).items.map fun a =>
    ⟨.hole (.inr (test a.1 a.2)),
      (rhs a.1 a.2 (decide (b = a.1.flip))).sub (Pattern.hole ∘ Sum.inr)⟩

def output (xs : Binary.Cover X) (b : Bool) (C : System X (Q ⊕ X)) :=
  liftBase C ++ wiring xs b

def roster (xs : Binary.Cover X) (qs : Binary.Cover Q) := qs.sum (Pins.slots xs)

def compile (xs : Binary.Cover X) (qs : Binary.Cover Q)
    (p : Bool → PinsFor X Q) (C : Bool → System X (Q ⊕ X)) :=
  Answer (roster xs qs).items (assignment (p false) false) (assignment (p true) true)
    (output xs false (C false)) (output xs true (C true))

variable (p : PinsFor X Q) (b : Bool) (v : Val X)

theorem base_port (q : Q) :
    ports (assignment p b) v (.inl q) = ports p (data v) q := by
  simp only [ports,assignment,Pin.val_sub,Function.comp_apply,Rational.eval]
  rfl

theorem old_row (C : System X (Q ⊕ X)) :
    Row (assignment p b) (liftBase C) v ↔ Row p C (data v) := by
  rw [Row,liftBase,Rational.holds_map,Row]
  have eq : (fun x : Q ⊕ X => Rational.eval (Sum.elim (ports (assignment p b) v) v)
        ((Pattern.hole ∘ Sum.map Sum.inl Sum.inl) x)) =
      Sum.elim (ports p (data v)) (data v) := by
    funext x
    cases x with
    | inl q => exact base_port p b v q
    | inr => rfl
  rw [eq]

theorem wiring_iff (xs : Binary.Cover X) :
    Row (assignment p b) (wiring xs b) v ↔ Tests b v := by
  simp only [Row,Rational.Holds,wiring,List.forall_mem_map,(checks xs).complete,
    forall_const,Rational.eval_sub,Rational.eval,Function.comp_apply,Sum.elim_inr]
  exact ⟨fun h m t => h (m,t),fun h u => h _ _⟩

theorem output_iff (xs : Binary.Cover X) (C : System X (Q ⊕ X)) :
    Row (assignment p b) (output xs b C) v ↔ Row p C (data v) ∧ Tests b v := by
  rw [← old_row p b v,← wiring_iff p b v xs]
  simp [Row,output,Rational.Holds,or_imp,forall_and]

end JCA.RationalWire

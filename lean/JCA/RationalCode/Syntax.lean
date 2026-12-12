import JCA.RationalPins.Rosters
import JCA.RationalPins.Syntax

namespace JCA.RationalCode
open RationalTrees RationalReplay

/-- The alphabet is independent of the variable and monitor types. -/
inductive Symbol where
  | atom | fork | tick | cons | nil
  | payload (b : Bool) | tag (b : Bool) | clock (b : Bool)
  | digit | zero
  deriving DecidableEq

def rank : Symbol → Nat
  | .atom | .nil | .zero => 0
  | .fork => 2
  | .cons => 4
  | _ => 1

def alphabet : Binary.Cover Symbol where
  items := [.atom,.fork,.tick,.cons,.nil,.payload false,.payload true,.tag false,
    .tag true,.clock false,.clock true,.digit,.zero]
  complete := by
    intro s
    cases s with
    | payload b | tag b | clock b => cases b <;> simp
    | _ => simp

theorem count : alphabet.items.length = 13 := rfl

variable {X Y V W : Type}

def head : Letter X → Symbol
  | .atom => .atom
  | .fork => .fork
  | .tick => .tick
  | .cons => .cons
  | .nil => .nil
  | .payload _ b _ => .payload b
  | .tag _ b _ => .tag b
  | .clock _ b _ => .clock b

def digits : Nat → Pattern rank Y
  | 0 => .node .zero Fin.elim0
  | n + 1 => .node .digit (fun _ => digits n)

variable [DecidableEq X] (xs : Binary.Cover X)

def number := (Pins.letters xs).number

theorem number_lt (f : Letter X) : number xs f < 5 + xs.items.length * 384 := by
  rw [← Pins.letters_count xs]
  exact (Pins.letters xs).number_lt _

/-- Only formerly nullary monitor symbols gain a child. Its numeral
    records the full source letter, including the monitor identity. -/
def children (code : Nat → V) :
    (f : Letter X) → (Fin (arity f) → V) → Fin (rank (head f)) → V
  | .atom,a => a
  | .fork,a => a
  | .tick,a => a
  | .cons,a => a
  | .nil,a => a
  | .payload m b i,_ => fun _ => code (number xs (.payload m b i))
  | .tag m b i,_ => fun _ => code (number xs (.tag m b i))
  | .clock m b i,_ => fun _ => code (number xs (.clock m b i))

theorem children_map (code : Nat → V) (f : Letter X) (a : Fin (arity f) → V)
    (g : V → W) :
    (fun i => g (children xs code f a i)) = children xs (g ∘ code) f (g ∘ a) := by
  cases f <;> rfl

def term : Pattern (arity (X := X)) Y → Pattern rank Y
  | .hole y => .hole y
  | .node f a => .node (head f) (children xs digits f (fun i => term (a i)))

def pin (p : Pins.Form X Y) : Pin rank Y :=
  ⟨head p.head,children xs digits p.head (fun i => term xs (p.args i))⟩

def equations (C : Constraint (arity (X := X)) Y) : Constraint rank Y :=
  C.map fun e => ⟨term xs e.lhs,term xs e.rhs⟩

end JCA.RationalCode

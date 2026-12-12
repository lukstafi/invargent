import JCA.Turing.Machine

namespace JCA.Turing.Diagonal

abbrev Q (states : Nat) := Fin (states+1)
abbrev A (extra : Nat) := Fin (extra+3)
abbrev Instr (states extra : Nat) := Option (Q states × A extra × Dir)

/-- The public alphabet is binary. A machine may use any finite
    number of additional work symbols beyond blank and the two bits. -/
structure Program where
  states : Nat
  extra : Nat
  initial : Q states
  next : Q states → A extra → Instr states extra

def cover (n : Nat) : Binary.Cover (Fin n) where
  items := List.finRange n
  complete i := List.mem_ofFn.mpr ⟨i,rfl⟩

def letter (extra : Nat) (b : Bool) : A extra := if b then ⟨2,by omega⟩ else ⟨1,by omega⟩

theorem distinct (extra : Nat) (a b : Bool) :
    letter extra a = letter extra b ↔ a = b := by
  cases a <;> cases b <;> simp [letter,Fin.ext_iff]

def dir : Dir → Nat
  | .left => 0
  | .stay => 1
  | .right => 2

def entry {s e : Nat} : Instr s e → Nat
  | none => 0
  | some (q,a,d) => 3 * ((e+3)*q.val + a.val) + dir d + 1

namespace Program

variable (p : Program)

def statesCover : Binary.Cover (Q p.states) := cover _
def alphabet : Binary.Cover (A p.extra) := cover _

def machine : Machine (Q p.states) (A p.extra) :=
  ⟨p.initial,⟨0,by omega⟩,p.next⟩

def word (w : List Bool) : List (A p.extra) := w.map (letter p.extra)

theorem nonblank (b : Bool) : letter p.extra b ≠ p.machine.blank := by
  cases b <;> simp [letter,machine]

def Accepts (w : List Bool) := p.machine.Halts (p.word w)

/-- Three header fields followed by the transition table in row order.
    Each natural n is written as n ones and a terminating zero. -/
def fields : List Nat :=
  p.states :: p.extra :: p.initial.val ::
    (List.ofFn fun q => List.ofFn fun a => entry (p.next q a)).flatten

def encode : List Bool :=
  p.fields.flatMap fun n => List.replicate n true ++ [false]

def Self := p.Accepts p.encode

end Program
end JCA.Turing.Diagonal

import JCA.Stacks.Machine

namespace JCA.Turing

inductive Dir
  | left
  | stay
  | right
  deriving DecidableEq, Repr

/-- A missing instruction halts. A present instruction gives the new
    state, symbol to write at the current head, and head movement. -/
structure Machine (Q A : Type) where
  initial : Q
  blank : A
  next : Q → A → Option (Q × A × Dir)

/-- Locations are absolute. A write at one location leaves every other
    location unchanged. Neither end of the tape has a boundary. -/
structure Point (Q A : Type) where
  state : Q
  head : Int
  tape : Int → A

def Dir.shift : Dir → Int
  | .left => -1
  | .stay => 0
  | .right => 1

variable {Q A : Type}

def Point.move (x : Point Q A) (q : Q) (a : A) (d : Dir) : Point Q A :=
  ⟨q, x.head + d.shift, fun i => if i = x.head then a else x.tape i⟩

namespace Machine
variable (M : Machine Q A)

def input (w : List A) : Point Q A :=
  ⟨M.initial, 0, fun i => if i < 0 then M.blank else w[i.toNat]?.getD M.blank⟩

/-- There exists a finite sequence of instructions ending at a
    state and scanned symbol with no instruction. -/
inductive Terminates : Point Q A → Prop
  | halt {x} : M.next x.state (x.tape x.head) = none → Terminates x
  | step {x q a d} : M.next x.state (x.tape x.head) = some (q,a,d) →
      Terminates (x.move q a d) → Terminates x

def Halts (w : List A) := M.Terminates (M.input w)

end Machine

/-- A finite window around the head. The first right symbol is the
    scanned symbol. Every position outside the window is blank. -/
structure Window (Q A : Type) where
  state : Q
  left : List A
  right : List A
  deriving DecidableEq, Repr

namespace Window

def cell (blank : A) (s : List A) (n : Nat) := s[n]?.getD blank

def top (blank : A) (s : List A) := cell blank s 0

def move (blank : A) (x : Window Q A) (q : Q) (a : A) : Dir → Window Q A
  | .left => ⟨q, x.left.tail, top blank x.left :: a :: x.right.tail⟩
  | .stay => ⟨q, x.left, a :: x.right.tail⟩
  | .right => ⟨q, a :: x.left, x.right.tail⟩

def initial (M : Machine Q A) (w : List A) : Window Q A := ⟨M.initial,[],w⟩

structure Matches (blank : A) (x : Window Q A) (p : Point Q A) : Prop where
  state : x.state = p.state
  left : ∀ n : Nat, cell blank x.left n = p.tape (p.head - n - 1)
  right : ∀ n : Nat, cell blank x.right n = p.tape (p.head + n)

variable (M : Machine Q A)

def read (x : Window Q A) := M.next x.state (top M.blank x.right)

inductive Finishes : Window Q A → Prop
  | halt {x} : read M x = none → Finishes x
  | step {x q a d} : read M x = some (q,a,d) →
      Finishes (move M.blank x q a d) → Finishes x

end Window
end JCA.Turing

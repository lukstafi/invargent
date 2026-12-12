import JCA.PrimeCM.TapePath
import JCA.Turing.Reduction
import JCA.Stacks.Codec

namespace JCA.PrimeCM.Tape
open Turing

abbrev Digit (n : Nat) := Fin (n+2)
abbrev Task := Bool ⊕ Dir

/-- Pop from the right stack to read a symbol. A move to the left
    also pops the left stack. Its digit is pushed back on the right. -/
inductive State (Q : Type) (n : Nat)
  | halt
  | pop (q : Q) (left : Bool) (i : Digit n)
  | carry (q : Q) (left : Bool)
  | push (q : Q) (d : Dir) (i : Digit n)
  | pump (q : Q) (d : Dir) (i j : Digit n)
  | add (q : Q) (d : Dir) (i : Digit n)
  | restore (q : Q) (task : Task) (i : Digit n)
  | give (q : Q) (task : Task) (i : Digit n)
  deriving DecidableEq

variable {Q A S : Type} {n : Nat}

/-- True selects the left stack, stored in register A. -/
def pose (left : Bool) (q : S) (a t c : Nat) : Counter.Config S :=
  ⟨q,if left then a else t,if left then t else a,c⟩

def test (left : Bool) (z p : S) : Instruction S :=
  if left then .testA z p else .testB z p

def inc (left : Bool) (q : S) : Instruction S :=
  if left then .incA q else .incB q

def side : Dir → Bool
  | .right => true
  | _ => false

def active : Task → Bool
  | .inl left => left
  | .inr d => side d

def resume (q : Q) (d : Dir) : State Q n :=
  .pop q (match d with | .left => true | _ => false) 0

def down (i : Digit n) : Digit n := ⟨i.val-1,by omega⟩
def full (n : Nat) : Digit n := ⟨n,by omega⟩

def count (q : Q) (left : Bool) (i : Digit n) : State Q n :=
  if h : i.val+1 < n+1 then .pop q left ⟨i.val+1,by omega⟩ else .carry q left

def again (q : Q) (d : Dir) (i j : Digit n) : State Q n :=
  if j.val = 0 then .push q d i else .pump q d i (down j)

variable (M : Machine Q A) (letters : Binary.Cover A)
abbrev Label (Q : Type) (letters : Binary.Cover A) := State Q letters.items.length
abbrev Value (letters : Binary.Cover A) := Digit letters.items.length

def symbol (i : Value letters) : A :=
  if i.val = 0 then M.blank else letters.items[i.val-1]?.getD M.blank

variable [DecidableEq A]

def digit (a : A) : Value letters :=
  ⟨letters.number a + 1,by have := letters.number_lt a; omega⟩

def dispatch (q : Q) (left : Bool) (a : A) : Label Q letters :=
  if left then .push q .stay (digit letters a)
  else match M.next q a with
       | none => .halt
       | some (r,b,d) => .push r d (digit letters b)

def finish (q : Q) (task : Task) (i : Value letters) : Label Q letters :=
  match task with
  | .inl left => dispatch M letters q left (symbol M letters i)
  | .inr d => .add q d i

def compile : Program (Label Q letters) where
  code
    | .halt => .halt
    | .pop q left i => test left (.restore q (.inl left) i) (count q left i)
    | .carry q left => .incC (.pop q left 0)
    | .push q d i => test (side d) (.restore q (.inr d) i)
        (.pump q d i (full letters.items.length))
    | .pump q d i j => .incC (again q d i j)
    | .restore q task i => .testC (finish M letters q task i) (.give q task i)
    | .give q task i => inc (active task) (.restore q task i)
    | .add q d i =>
      if i.val = 0 then .testC (resume q d) .halt else inc (side d) (.add q d (down i))

abbrev codec := Stacks.Codec.ofCover letters

def pack (x : Window Q A) : Counter.Config (Label Q letters) :=
  ⟨.pop x.state false 0,(codec letters).pack x.left,(codec letters).pack x.right,0⟩

def enter (w : List A) := pack letters (Window.initial M w)

end JCA.PrimeCM.Tape

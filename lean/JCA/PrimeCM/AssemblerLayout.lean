import JCA.Repeated.CM2

namespace JCA.PrimeCM.Assembler
open Repeated CM2

/-- Every instruction occupies three consecutive CM2 addresses.
    The final pair in a nonhalting block implements the fall-through
    jump by incrementing and immediately decrementing the left counter. -/
structure Block where
  first : Op
  second : Op
  third : Op

def Block.emit (b : Block) : Code := [b.first,b.second,b.third]

def Block.At (b : Block) (M : Code) (i : Nat) : Prop :=
  M[i]? = some b.first ∧ M[i+1]? = some b.second ∧ M[i+2]? = some b.third

variable {Q : Type}

theorem locate (f : Q → Block) {xs : List Q} {i : Nat} {q : Q} (h : xs[i]? = some q) :
    (f q).At (xs.flatMap (fun r => (f r).emit)) (3*i) := by
  induction xs generalizing i with
  | nil => simp at h
  | cons r xs ih =>
    cases i with
    | zero =>
      obtain rfl : r = q := Option.some.inj h
      exact ⟨rfl,rfl,rfl⟩
    | succ i =>
      rw [Nat.mul_succ]
      exact ih h

variable [DecidableEq Q]

def pc (qs : Binary.Cover Q) (q : Q) := 3*qs.number q

def enter (qs : Binary.Cover Q) (v : Config Q) : Point := ⟨pc qs v.state,v.left,v.right⟩

def out (qs : Binary.Cover Q) := 3*qs.items.length

def block (qs : Binary.Cover Q) : Instruction Q → Block
  | .halt => ⟨.incL,.decL (out qs),.incL⟩
  | .incL q => ⟨.incL,.incL,.decL (pc qs q)⟩
  | .incR q => ⟨.incR,.incL,.decL (pc qs q)⟩
  | .testL z p => ⟨.decL (pc qs p),.incL,.decL (pc qs z)⟩
  | .testR z p => ⟨.decR (pc qs p),.incL,.decL (pc qs z)⟩

variable (p : Program Q) (qs : Binary.Cover Q)

def compile : Code := qs.items.flatMap fun q => (block qs (p.code q)).emit

theorem length : (compile p qs).length = out qs := by
  unfold compile out
  induction qs.items with
  | nil => rfl
  | cons q xs ih => simp [Block.emit,Nat.mul_succ] at ih ⊢; omega

theorem location (q : Q) : (block qs (p.code q)).At (compile p qs) (pc qs q) := by
  apply locate (fun r => block qs (p.code r))
  rw [List.getElem?_eq_getElem (qs.number_lt q)]
  exact congrArg some (qs.get_position q)

end JCA.PrimeCM.Assembler

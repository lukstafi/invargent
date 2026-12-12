import JCA.RigidCode.Alphabet

namespace JCA.RigidCode
open Chains
variable {C X I : Type}

inductive Tag where
  | num (n : Nat)
  | box
  | data

structure Value (C : Type) where
  tag : Tag
  tree : Data C

variable (cs : Binary.Cover C) (a : C)

/-- Only a left numeral can open a frame. Wrapping the first
    argument of a fork in a box also handles substitutions that
    insert a numeral where a source value was expected. -/
def join (l r : Value C) : Value C :=
  match l.tag with
  | .num 0 => ⟨.num (match r.tag with | .num n => n+1 | _ => 0),.leaf a⟩
  | .num 1 => ⟨.box,r.tree⟩
  | .num (n+2) => ⟨.data,.leaf (cs.items[n]?.getD a)⟩
  | .box => ⟨.data,.fork l.tree r.tree⟩
  | .data => ⟨.data,.leaf a⟩

def read : Tree → Value C
  | .leaf _ => ⟨.num 0,.leaf a⟩
  | .fork l r => join cs a (read l) (read r)

theorem numeral (n : Nat) : read cs a (digit () n) = ⟨.num n,.leaf a⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [digit,read,ih]; rfl

theorem read_cell (l r : Tree) :
    read cs a (cell () l r) = ⟨.data,.fork (read cs a l).tree (read cs a r).tree⟩ := rfl

variable [DecidableEq C]

theorem read_mark (c : C) :
    read cs a (mark () (cs.number c)) = ⟨.data,.leaf c⟩ := by
  rw [mark,read,numeral]
  have h : cs.items[cs.number c]? = some c := by
    rw [List.getElem?_eq_getElem (cs.number_lt _)]
    exact congrArg some (cs.get_position c)
  simp [join,h]

theorem decode (t : Data C) : read cs a (code cs t) = ⟨.data,t⟩ := by
  induction t with
  | leaf c => exact read_mark cs a c
  | fork l r ih jh => rw [code,read_cell,ih,jh]

theorem project (d : X → Tree) (t : Term C X) :
    (read cs a (value d (term cs t))).tree = value (fun x => (read cs a (d x)).tree) t := by
  induction t with
  | leaf s =>
    cases s with
    | inr => rfl
    | inl c =>
      rw [substitute]
      exact congrArg Value.tree (read_mark cs a c)
  | fork l r ih jh =>
    change Data.fork (read cs a (value d (term cs l))).tree
      (read cs a (value d (term cs r))).tree = _
    rw [ih,jh]; rfl

end JCA.RigidCode

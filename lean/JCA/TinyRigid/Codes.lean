import JCA.RigidCode.Parser

namespace JCA.TinyRigid
open Chains
variable {C X I : Type}

open RigidCode (digit Value Tag)

abbrev Bin := Data Unit

variable (cs : Binary.Cover C) (a : C)

def join (l r : Value C) : Value C :=
  match l.tag,r.tag with
  | .num 0,.num n => ⟨.num (n+1),.fork l.tree r.tree⟩
  | .num (n+1),.num 0 => ⟨.data,.leaf (cs.items[n]?.getD a)⟩
  | _,_ => ⟨.data,.fork l.tree r.tree⟩

def read : Bin → Value C
  | .leaf _ => ⟨.num 0,.leaf a⟩
  | .fork s t => join cs a (read s) (read t)

theorem numeral (n : Nat) : (read cs a (digit () n)).tag = .num n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [digit,read]
    change (join cs a ⟨.num 0,.leaf a⟩ (read cs a (digit () n))).tag = _
    simp [join,ih]

/-- A constant code always has two unequal children. Hence a
    duplicated term remains a visible fork even when the term
    itself is a numeral or a proper fragment of a code. -/
theorem duplicate (t : Bin) :
    (read cs a (.fork t t)).tree = .fork (read cs a t).tree (read cs a t).tree := by
  rw [read]
  generalize read cs a t = v
  rcases v with ⟨((_ | _)|_|_),s⟩ <;> rfl

variable [DecidableEq C]

def code : Data C → Bin
  | .leaf c => .fork (digit () (cs.number c + 1)) (.leaf ())
  | .fork l r => .fork (code l) (code r)

theorem decode (t : Data C) : read cs a (code cs t) = ⟨.data,t⟩ := by
  induction t with
  | leaf c =>
    have h : cs.items[cs.number c]? = some c := by
      rw [List.getElem?_eq_getElem (cs.number_lt _)]
      exact congrArg some (cs.get_position c)
    rw [code,read]
    change join cs a _ ⟨.num 0,.leaf a⟩ = _
    simp [join,numeral,h]
  | fork l r ih jh => rw [code,read,ih,jh]; rfl

theorem prepend (t : Data C) (v : Bin) :
    read cs a (.fork (code cs t) v) = ⟨.data,.fork t (read cs a v).tree⟩ := by
  rw [read,decode]; rfl

def rules (H : List (Hyp C)) : List (Hyp Unit) :=
  H.map fun e => (code cs e.1,code cs e.2)

theorem forward {H : List (Hyp C)} {s t : Data C} (h : Equates H s t) :
    Equates (rules cs H) (code cs s) (code cs t) := by
  induction h with
  | refl => exact .refl _
  | hyp e m => exact .hyp (code cs e.1,code cs e.2) (List.mem_map.mpr ⟨e,m,rfl⟩)
  | symm _ ih => exact .symm ih
  | trans _ _ l r => exact .trans l r
  | fork _ _ l r => exact .fork l r

end JCA.TinyRigid

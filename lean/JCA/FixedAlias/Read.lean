import JCA.FixedAlias.Syntax

namespace JCA.FixedAlias
open Chains TwoRigid TwoVars.ShortLean
open TinyRigid (Bin Query)
variable {C S : Type} (P : Spec C S)

inductive Tag where
  | bit (b : Bool)
  | pair (x y : Bool)
  | index (n : Nat)
  | data

structure Reading (C S : Type) where
  tag : Tag
  tree : Raw C S

def both (x y : Tag) : Tag :=
  match x,y with
  | .bit i,.bit j => .pair i j
  | .pair _ _,.bit _ => .bit true
  | .bit _,.pair _ _ => .index 0
  | .bit _,.index n => .index (n+1)
  | _,_ => .data

def choose (n : Nat) (x y : Bool) : Symbol C S :=
  match P.machine.constants.items[n]? with
  | none => .guard
  | some c => selectPort c x y

def merge (l r : Reading C S) : Raw C S :=
  match l.tag,r.tag with
  | .pair _ _,.bit _ => .leaf .guard
  | .index n,.bit _ => .leaf (P.symbols.items[n]?.getD .guard)
  | .index n,.pair x y => .leaf (choose P n x y)
  | _,_ => .fork l.tree r.tree

def join (l r : Reading C S) : Reading C S :=
  ⟨both l.tag r.tag,merge P l r⟩

def read : Bin → Reading C S
  | .leaf _ => ⟨.bit false,.leaf .guard⟩
  | .fork l r => join P (read l) (read r)

theorem read_bit (b : Bool) :
    read P (bit b) = ⟨.bit b,.leaf .guard⟩ := by cases b <;> rfl

theorem read_index (n : Nat) : (read P (index n)).tag = .index n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change both (.bit false) (read P (index n)).tag = _
    rw [ih]; rfl

theorem duplicate (t : Bin) :
    (read P (.fork t t)).tree = .fork (read P t).tree (read P t).tree := by
  rw [read]
  generalize read P t = v
  rcases v with ⟨(_|_|_|_),_⟩ <;> rfl

variable [DecidableEq C] [DecidableEq S]

private theorem pos {A : Type} [DecidableEq A] (xs : Binary.Cover A) (u : A) :
    xs.items[xs.number u]? = some u := by
  rw [List.getElem?_eq_getElem (xs.number_lt _)]
  exact congrArg some (xs.get_position u)

omit [DecidableEq S] in
theorem read_gate (c : C) (x y : Bool) :
    read P (gate P c x y) = ⟨.data,.leaf (selectPort c x y)⟩ := by
  rw [gate,read,read,read_bit,read_bit]
  simp [join,both,merge,read_index,choose,pos]

theorem read_plain (s : Symbol C S) :
    read P (.fork (index (P.symbols.number s)) a) = ⟨.data,.leaf s⟩ := by
  rw [read]
  change join P _ ⟨.bit false,.leaf .guard⟩ = _
  simp [join,both,merge,read_index,pos]

theorem decode (t : Raw C S) : read P (code P t) = ⟨.data,t⟩ := by
  induction t with
  | leaf s =>
    rw [code]
    cases s with
    | test b c =>
      cases b
      · exact read_gate P c false false
      · exact read_plain P _
    | emit b c => exact read_gate P c true b
    | _ => exact read_plain P _
  | fork l r ih jh =>
    rw [code,read,ih,jh]
    rfl

theorem prepend (t : Raw C S) (u : Bin) :
    read P (.fork (code P t) u) = ⟨.data,.fork t (read P u).tree⟩ := by
  rw [read,decode]; rfl

end JCA.FixedAlias

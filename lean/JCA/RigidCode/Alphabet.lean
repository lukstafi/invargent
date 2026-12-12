import JCA.Chains.Source

namespace JCA.RigidCode
open Chains
variable {C X I : Type}

/-- A binary alphabet with only one constant. -/
abbrev Tree := Data Unit

def digit {Y : Type} (a : Y) : Nat → Data Y
  | 0 => .leaf a
  | k+1 => .fork (.leaf a) (digit a k)

def cell {Y : Type} (a : Y) (l r : Data Y) :=
  Data.fork (.fork (digit a 1) l) r

def mark {Y : Type} (a : Y) (k : Nat) := Data.fork (digit a (k+2)) (.leaf a)

variable (cs : Binary.Cover C) [DecidableEq C]

def code : Data C → Tree
  | .leaf c => mark () (cs.number c)
  | .fork l r => cell () (code l) (code r)

def term : Term C X → Term Unit X
  | .leaf (.inl c) => mark (.inl ()) (cs.number c)
  | .leaf (.inr x) => .leaf (.inr x)
  | .fork l r => cell (.inl ()) (term l) (term r)

theorem digit_sub (d : X → Tree) (k : Nat) :
    value d (digit (.inl ()) k) = digit () k := by
  induction k <;> simp_all [digit,value]

theorem substitute (d : X → Tree) (t : Term C X) :
    value d (term cs t) = match t with
      | .leaf (.inl c) => mark () (cs.number c)
      | .leaf (.inr x) => d x
      | .fork l r => cell () (value d (term cs l)) (value d (term cs r)) := by
  rcases t with (c|x)|⟨l,r⟩
  · simp only [term,mark,value,digit_sub]
  · rfl
  · rfl

theorem commute (d : X → Data C) (t : Term C X) :
    value (code cs ∘ d) (term cs t) = code cs (value d t) := by
  induction t with
  | leaf a => cases a <;> rw [substitute] <;> rfl
  | fork s t l r =>
    change cell () (value _ (term cs s)) (value _ (term cs t)) = _
    rw [l,r]; rfl

def rules (H : List (Hyp C)) : List (Hyp Unit) :=
  H.map (fun e => (code cs e.1,code cs e.2))

theorem forward {H : List (Hyp C)} {s t : Data C} (h : Equates H s t) :
    Equates (rules cs H) (code cs s) (code cs t) := by
  induction h with
  | refl => exact .refl _
  | hyp e mem => exact .hyp (code cs e.1,code cs e.2) (List.mem_map.mpr ⟨e,mem,rfl⟩)
  | symm _ ih => exact .symm ih
  | trans _ _ l r => exact .trans l r
  | fork _ _ l r => exact .fork (.fork (.refl _) l) r

end JCA.RigidCode

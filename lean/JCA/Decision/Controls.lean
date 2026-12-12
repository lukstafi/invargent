import JCA.Decision.Emit

namespace JCA.Decision.Controls
open Certificate Pattern

def rank (b : Bool) : Nat := if b then 2 else 0

def zero : Term rank n := node false Fin.elim0

def pair (x y : Term rank n) : Term rank n :=
  node true fun i => if i.val = 0 then x else y

def alphabet : Alphabet rank := ⟨.node false Fin.elim0,false,true,Bool.false_ne_true⟩

theorem all : ∀ s, s ∈ [false,true] := by decide

def u : Term rank 3 := hole 0
def v : Term rank 3 := hole 1
def y : Term rank 3 := hole 2

/-- One descent, then a clash. -/
example : (unify [⟨pair u zero,pair u (pair v v)⟩]).isSome = false := by decide

/-- Two bindings would create a cycle. The second fails the occurs check. -/
example : (unify [⟨u,v⟩,⟨v,pair u zero⟩]).isSome = false := by decide

example : check [⟨pair u y,pair v v⟩] [⟨y,u⟩] = true := by decide

example : check [⟨pair u y,pair v v⟩] [⟨y,zero⟩] = false := by decide

def before (j : Fin 3) := j.val < 2
instance : DecidablePred before := fun j => inferInstanceAs (Decidable (j.val < 2))

def D : Constraint rank (Fin 3) := [⟨u,pair v zero⟩]
def C : Constraint rank (Fin 3) := [⟨y,v⟩]

/-- The first prefix from the opening example of the one-implication
    section. The output can copy the second input directly. -/
example : HasPrefixAnswer before (fun _ : Unit => D) (fun _ => C) := by
  apply (one_iff before [false,true] D C all alphabet).mp
  decide

def output : Option (Constraint rank (Fin 3 ⊕ Empty)) :=
  synthesize before [false,true] D C

def expected : Constraint rank (Fin 3 ⊕ Empty) :=
  [⟨.hole (.inl 2),.hole (.inl 1)⟩]

example : output = some expected := by rfl

example : Valid before expected ∧
    Answers (fun _ : Unit => D) (fun _ => C) (projects expected) :=
  synthesis_sound before [false,true] D C all alphabet rfl

/-- With no given premise the output must construct the requested
    binary node. No height-one strategy can work. -/
def build : Constraint rank (Fin 3) := [⟨y,pair v u⟩]
example : (one before [false,true] [] build).map Prod.fst = some 2 := by decide

def finite (_ : Bool) := 0
def tiny : Alphabet finite := ⟨.node false Fin.elim0,false,true,Bool.false_ne_true⟩
def late (i : Fin 2) := i.val = 1
instance : DecidablePred late := fun i => inferInstanceAs (Decidable (i.val = 1))
def copy : Constraint finite (Fin 2) := [⟨.hole 0,.hole 1⟩]

/-- An output before the input cannot copy it. With two constants
    the entire negative search is small enough for the kernel. -/
example : ¬ HasPrefixAnswer late (fun _ : Unit => []) (fun _ => copy) := by
  rw [← one_iff late [false,true] [] copy all tiny]
  decide

end JCA.Decision.Controls

import JCA.Decision.Controls
import JCA.Decision.Inputs

namespace JCA.Decision.Controls
open Pattern Certificate

def moves (inputs : List (Fin n)) (i : Fin n) : Prop := i ∈ inputs
instance (inputs : List (Fin n)) : DecidablePred (moves inputs) :=
  fun i => inferInstanceAs (Decidable (i ∈ inputs))

def runAt (inputs : List (Fin n)) (D C : Constraint rank (Fin n)) :=
  run (moves inputs) [false,true] alphabet.base D C

theorem correct (inputs : List (Fin n)) (D C : Constraint rank (Fin n)) :
    (runAt inputs D C).isSome = true ↔
      HasPrefixAnswer (moves inputs) (fun _ : Unit => D) (fun _ => C) :=
  run_iff _ _ _ _ _ all alphabet

/-- Return v before the move v. A projection from h = f(v,a) fails. -/
example : ¬ HasPrefixAnswer (moves [0,2])
    (fun _ : Unit => [⟨u,pair y zero⟩]) (fun _ => [⟨v,y⟩]) := by
  rw [← correct]
  decide

/-- Initial d may be pinned by h = d. A free input cannot be exposed
    through a ground datum. -/
def expose : Constraint rank (Fin 2) := [⟨hole 0,hole 1⟩]
example : (runAt [1] expose expose).isSome = true := by decide
example : (runAt [1] [] expose).isSome = false := by decide

namespace Proper
def h : Term rank 4 := hole 0
def out : Term rank 4 := hole 1
def r : Term rank 4 := hole 2
def z : Term rank 4 := hole 3
def input : Constraint rank (Fin 4) := [⟨h,pair r (pair r zero)⟩]
def goal : Constraint rank (Fin 4) := [⟨out,pair r z⟩]

/-- The canonical grounding z = a fails. Copying h at the earlier
    output forces z to the proper subterm f(r,a). -/
example : (Active.two (moves [0,2]) alphabet.base input goal).isSome = false := by decide

def exactResult : Constraint rank (Fin 4 ⊕ Empty) :=
  [⟨hole (.inl 1),hole (.inl 0)⟩,
    ⟨hole (.inl 3),node true fun i =>
      if i.val = 0 then hole (.inl 2) else node false Fin.elim0⟩]

attribute [local instance] termEq

def agrees : Option (Constraint rank (Fin 4 ⊕ Empty)) → Bool
  | some [⟨x,p⟩,⟨y,q⟩] =>
    decide (x = hole (.inl 1) ∧ p = hole (.inl 0) ∧ y = hole (.inl 3) ∧
      q = node true fun i => if i.val = 0 then hole (.inl 2) else node false Fin.elim0)
  | _ => false

theorem exhibits : runAt [0,2] input goal = some exactResult := by
  have eq : agrees (runAt [0,2] input goal) = true := by decide
  generalize runAt [0,2] input goal = r at *
  unfold agrees at eq
  split at eq
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := of_decide_eq_true eq
    rfl
  · contradiction

example : Valid (moves [0,2]) exactResult ∧
    Answers (fun _ : Unit => input) (fun _ => goal) (projects exactResult) :=
  run_sound _ _ alphabet.base _ _ all alphabet exhibits

/-- Move z before r. Now even the necessary proper subterm is unavailable. -/
example : (runAt [0,3] [⟨h,pair z (pair z zero)⟩] [⟨out,pair z r⟩]).isSome = false := by
  decide

def count (inputs : List (Fin 4)) (D C : Constraint rank (Fin 4)) :=
  (unify D).bind fun μ => (unify (D ++ C)).map fun ν =>
    (Active.candidates (moves inputs) μ ν).length

example : count [0,2] input goal = some 1 := by decide
example : count [0,3] [⟨h,pair z (pair z zero)⟩] [⟨out,pair z r⟩] = some 6 := by decide
end Proper

namespace Initial
def d : Term rank 5 := hole 0
def h : Term rank 5 := hole 1
def y : Term rank 5 := hole 2
def w : Term rank 5 := hole 3
def r : Term rank 5 := hole 4
def pin : Constraint rank (Fin 5) := [⟨h,pair r d⟩]

/-- The output precedes r. Choose d = f(a,a) and copy h. A second
    output forcing d = a invalidates the shared choice. -/
example : (runAt [1,4] pin [⟨y,pair r (pair zero zero)⟩]).isSome = true := by decide
example : (runAt [1,4] pin [⟨y,pair r (pair zero zero)⟩,⟨w,pair r zero⟩]).isSome = false := by
  decide
end Initial

namespace Shared
def h : Term rank 6 := hole 0
def k : Term rank 6 := hole 1
def y : Term rank 6 := hole 2
def w : Term rank 6 := hole 3
def r : Term rank 6 := hole 4
def z : Term rank 6 := hole 5
def active : Constraint rank (Fin 6) := [⟨h,pair r (pair r zero)⟩,⟨k,pair (pair zero r) r⟩]
def left : Eqn rank (Fin 6) := ⟨y,pair r z⟩
def right : Eqn rank (Fin 6) := ⟨w,pair z r⟩

/-- Each early output works alone. The pair requires two different
    values for the last output z. -/
example : (runAt [0,1,4] active [left]).isSome = true := by decide
example : (runAt [0,1,4] active [right]).isSome = true := by decide
example : (runAt [0,1,4] active [left,right]).isSome = false := by decide
end Shared

namespace Unary
def arity (b : Bool) := if b then 1 else 0
def a : Tree arity := .node false Fin.elim0
def g (x : Term arity 3) : Term arity 3 := node true (fun _ => x)
def prem : Constraint arity (Fin 3) := [⟨hole 0,g (hole 2)⟩]

example : (Active.two (moves [0,2]) a prem [⟨hole 1,g (g (hole 2))⟩]).isSome = true := by decide
example : (Active.two (moves [0,2]) a prem [⟨hole 1,hole 2⟩]).isSome = false := by decide
end Unary
end JCA.Decision.Controls

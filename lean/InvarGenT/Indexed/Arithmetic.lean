import InvarGenT.Symbolic.Pipeline

namespace InvarGenT.Indexed
open Symbolic SortModel

inductive Op where
  | add
  | sub
  | mul
  | min
  | max
deriving DecidableEq

def integers : SortModel where
  V := Int
  base := 0
  World := Unit
  coord _ _ := 0
  Op := Op
  op
    | .add => (· + ·)
    | .sub => (· - ·)
    | .mul => (· * ·)
    | .min => min
    | .max => max
  le := (· ≤ ·)
  antisymm _ _ := Int.le_antisymm
  refl := Int.le_refl

abbrev Num := Term integers
abbrev Atom := Test integers
abbrev F := Form integers.language
abbrev Val := Name → Int
abbrev Solver := Request integers.language → Result

def val (ρ : Val) (t : Num) : Int := t.eval () ρ
def holds (ρ : Val) (a : Atom) := a.holds () ρ
def allHold (ρ : Val) (ps : List Atom) := ∀ a ∈ ps, holds ρ a
def valid (ρ : Val) (f : F) := f.Holds () ρ

def run (solve : Solver) (n : Nat) (f : F) := diagnose solve n false f

theorem checked {solve : Solver} (trust : Trusted solve) {n : Nat} {f : F}
    (ok : run solve n f) (ρ : Val) : valid ρ f := accepted trust ok () ρ

end InvarGenT.Indexed

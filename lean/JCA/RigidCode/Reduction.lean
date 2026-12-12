import JCA.RigidCode.Parser

namespace JCA.RigidCode
open Chains
variable {C X I : Type}

def Agree (H : List (Hyp C)) (x y : Value C) :=
  x.tag = y.tag ∧ Equates H x.tree y.tree

variable (cs : Binary.Cover C) (a : C)

theorem compatible {H : List (Hyp C)} {x y z w : Value C} (l : Agree H x y) (r : Agree H z w) :
    Agree H (join cs a x z) (join cs a y w) := by
  rcases x with ⟨k,l₁⟩
  rcases y with ⟨k',l₂⟩
  rcases z with ⟨j,r₁⟩
  rcases w with ⟨j',r₂⟩
  obtain ⟨rfl,h⟩ := (show k = k' ∧ Equates H l₁ l₂ from l)
  obtain ⟨rfl,g⟩ := (show j = j' ∧ Equates H r₁ r₂ from r)
  match k with
  | .num 0 | .num (_+2) | .data => exact ⟨rfl,.refl _⟩
  | .num 1 => exact ⟨rfl,g⟩
  | .box => exact ⟨rfl,.fork h g⟩

variable [DecidableEq C]

theorem reverse {H : List (Hyp C)} {s t : Tree} (h : Equates (rules cs H) s t) :
    Agree H (read cs a s) (read cs a t) := by
  induction h with
  | refl => exact ⟨rfl,.refl _⟩
  | hyp e mem =>
    obtain ⟨q,h,rfl⟩ := List.mem_map.mp mem
    simp only [decode]
    exact ⟨rfl,.hyp q h⟩
  | symm _ ih => exact ⟨ih.1.symm,.symm ih.2⟩
  | trans _ _ l r => exact ⟨l.1.trans r.1,.trans l.2 r.2⟩
  | fork _ _ l r => exact compatible cs a l r

variable (R : System I C X)

def compile : System I Unit X where
  goals := R.goals
  constants := ⟨[()],fun _ => .head _⟩
  variables := R.variables
  base := ()
  rules i := rules R.constants (R.rules i)
  lhs i := term R.constants (R.lhs i)
  rhs i := term R.constants (R.rhs i)

theorem encode_solution {d : X → Data C} (h : R.Solves d) :
    (compile R).Solves (code R.constants ∘ d) := by
  intro i
  simp only [compile,commute]
  exact forward R.constants (h i)

def extract (d : X → Tree) := fun x => (read R.constants R.base (d x)).tree

theorem recover_solution {d : X → Tree} (h : (compile R).Solves d) :
    R.Solves (extract R d) := by
  intro i
  have eq := (reverse R.constants R.base (H := R.rules i) (h i)).2
  simp only [compile,project] at eq
  exact eq

theorem reduction : (∃ d, (compile R).Solves d) ↔ ∃ d, R.Solves d :=
  ⟨fun ⟨_,h⟩ => ⟨_,recover_solution R h⟩,fun ⟨_,h⟩ => ⟨_,encode_solution R h⟩⟩

end JCA.RigidCode

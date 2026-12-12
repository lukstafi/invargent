import JCA.Programs.Explicit
import JCA.Chains.Controls

namespace JCA.Programs.Fixed.Pin
open Binary Chains

variable {I C X : Type} (M : System I C X) (x : X)

def ground : Data C → Chains.Term C X
  | .leaf c => .leaf (.inl c)
  | .fork l r => .fork (ground l) (ground r)

@[simp] theorem value_ground (d : X → Data C) (w : Data C) : value d (ground w) = w := by
  induction w <;> simp_all [ground,value]

/-- Prepend a goal with no hypotheses. Its left side is the input
    and its right side is the distinguished source variable. -/
def pin (w : Data C) : System (Option I) C X :=
  { M.augment with
    lhs := fun i => Option.elim i (ground w) M.lhs
    rhs := fun i => Option.elim i (.leaf (.inr x)) M.rhs }

theorem solves (w : Data C) (d : X → Data C) :
    (pin M x w).Solves d ↔ M.Solves d ∧ d x = w := by
  constructor
  · intro h
    have e : value d (ground w) = d x := Controls.free (h none)
    exact ⟨fun i => h (some i),by rw [← e,value_ground]⟩
  · rintro ⟨h,e⟩ (_|i)
    · change Equates [] (value d (ground w)) (d x)
      rw [value_ground,e]
      exact .refl _
    · exact h i

variable [DecidableEq I] [DecidableEq C]

def E := (pin M x (.leaf M.base)).index none

def left (w : Data C) : Goal → Source M.augment.alphabet (Option I × X) :=
  (pin M x w).leftGoal

/-- All indices, constructor parameters and arities stay fixed. -/
def matchOf [DecidableEq X] (w : Data C) := program (E M x) (left M x w)

theorem instance_iff (w : Data C) :
    HasAnswer (D (E M x) (left M x w)) (Fixed.C (E M x) (left M x w)) ↔
      ∃ d, M.Solves d ∧ d x = w := by
  rw [reduction (E M x) (left M x w) (atom none M.base)]
  exact ((pin M x w).chains none).trans (exists_congr (solves M x w))

theorem match_iff [DecidableEq X] (w : Data C) (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    Core.Inhabits (matchOf M x w) Core.binary Γ inv ↔ ∃ d, M.Solves d ∧ d x = w :=
  (Core.typing _ (compiles _ _) Γ inv).trans
    ((compiles _ _).binary.trans (instance_iff M x w))

abbrev Field (I X : Type) := Problem.Coord (Option I × X) Goal

def blank : Field I X := .inr (.test,true)

theorem K_fixed [DecidableEq X] (w v : Data C) (i : Bool) :
    (matchOf M x w).K i = (matchOf M x v).K i := rfl

theorem U_fixed [DecidableEq X] (w v : Data C) (i : Bool) (j : Field I X)
    (outside : i ≠ false ∨ j ≠ blank) :
    (matchOf M x w).U i j = (matchOf M x v).U i j := by
  rcases j with y | ⟨(_|_|_),(_|_)⟩ <;> cases i <;> first | rfl | simp [blank] at outside

end JCA.Programs.Fixed.Pin

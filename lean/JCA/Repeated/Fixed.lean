import JCA.Repeated.Stable

namespace JCA.Repeated.Fixed
open Binary Branching Chains

variable {I C X S : Type} [DecidableEq I] [DecidableEq C]
  (B : System I C X) (l : I → Chains.Term C X) {r : S → Nat} (P : Padding r)

def conclusion := C0 B l P false
def other := P.rows B.compile.C true

theorem both : HasAnswer (D B P) (branches (conclusion B l P) (other B P)) ↔
    ∃ d, (setLeft B l).Solves d := by
  have split : branches (conclusion B l P) (other B P) = C0 B l P := by
    funext b
    cases b
    · rfl
    · exact (fixed_C B l P).symm
  rw [split,ordinary]

theorem one : HasAnswer (H B P) (branches (conclusion B l P) []) ↔
    ∃ d, (setLeft B l).Solves d := by
  have split : branches (conclusion B l P) [] = only B l P := by
    funext b
    cases b <;> rfl
  rw [split,example_iff]

end JCA.Repeated.Fixed

namespace JCA.Repeated.CM2
open Binary Branching Fixed

variable (M : Code) {S : Type} {r : S → Nat} (P : Padding r)

/-- Use a single symbol table for all configurations of M. -/
def anchor := rigid M ⟨0,0,0⟩

def row (x : Point) := conclusion (anchor M) (rigid M x).lhs P

theorem uniform (x : Point) :
    HasAnswer (D (anchor M) P) (branches (row M P x) (other (anchor M) P)) ↔ Terminates M x :=
  (both (anchor M) (rigid M x).lhs P).trans (rigid_iff M x)

theorem uniform_example (x : Point) :
    HasAnswer (H (anchor M) P) (branches (row M P x) []) ↔ Terminates M x :=
  (one (anchor M) (rigid M x).lhs P).trans (rigid_iff M x)

include P in
/-- No prefix. Fix the public names and both premises. Only one
    conclusion depends on the initial configuration. The same holds
    when replacing the second implication by one fixed equation
    requiring a witness. -/
theorem fixed_plain :
    ∃ V : Type, ∃ _ : Cover V, ∃ d e h c : Constraint r V, ∃ q : Point → Constraint r V,
      d.length = 1 ∧ e.length = 1 ∧ h.length = 1 ∧ c.length = 1 ∧
      ∀ x, (q x).length = 1 ∧
        (HasAnswer (branches d e) (branches (q x) c) ↔ Terminates M x) ∧
        (HasAnswer (branches d h) (branches (q x) []) ↔ Terminates M x) := by
  let B := anchor M
  refine ⟨_,B.compile.variables,D B P false,D B P true,H B P true,other B P,row M P,
    (P.shape B false).1,(P.shape B true).1,(P.example_shape B true).1,(P.shape B true).2,?_⟩
  intro x
  have ordinary : branches (D B P false) (D B P true) = D B P := by funext i; cases i <;> rfl
  have required : branches (D B P false) (H B P true) = H B P := by funext i; cases i <;> rfl
  rw [ordinary,required]
  exact ⟨(Fixed.shape B (rigid M x).lhs P false).2.1,uniform M P x,uniform_example M P x⟩

end JCA.Repeated.CM2

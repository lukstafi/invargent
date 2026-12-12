import JCA.Colouring.Single
import JCA.Colouring.Controls

namespace JCA.Colouring.Single.Examples
open Pattern Controls

/-- ∃x ∀u ∃y z ∀r. The premise fixes u to f(r,f(a,a)). -/
def U (i : Fin 5) := i = 1 ∨ i = 4
instance (i : Fin 5) : Decidable (U i) := by unfold U; infer_instance

theorem visible : Visible U 1 :=
  ⟨.inl rfl,by intro i j hi hj lt; simp only [U,Fin.ext_iff] at *; omega⟩

abbrev E := Constraint arity (Fin 5)

def D : E := [⟨hole 1,ternary.pair (hole 4) (lift ternary.two)⟩]

theorem only : InputOnly U D := by
  intro e mem i occ
  obtain rfl := List.mem_singleton.mp mem
  simp [occurs,ternary.occurs_pair] at occ
  exact occ

/-- The output y can copy u, but only if the earlier datum x takes
    the forced value f(a,a). The final z is built from two copies. -/
def positive : E := [⟨hole 2,ternary.pair (hole 4) (hole 0)⟩,
  ⟨hole 3,ternary.pair (hole 2) (hole 2)⟩]

def inconsistent : E := ⟨hole 0,lift ternary.atom⟩ :: positive
def project : E := [⟨hole 2,hole 4⟩]
def tooEarly : E := [⟨hole 0,hole 1⟩]

def run (C : E) := (solve ternary.atom U 1 D C).isSome

theorem run_iff (C : E) : run C = true ↔ One U D C := solve_iff ternary.alphabet visible only

theorem accept : One U D positive := (run_iff _).mp (by decide)
theorem reject_conflict : ¬ One U D inconsistent := by rw [← run_iff]; decide
theorem reject_projection : ¬ One U D project := by rw [← run_iff]; decide
theorem reject_data : ¬ One U D tooEarly := by rw [← run_iff]; decide

end JCA.Colouring.Single.Examples

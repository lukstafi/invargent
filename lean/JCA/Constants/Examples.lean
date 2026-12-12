import JCA.Constants.Reduction
import JCA.Constants.Solve

/- Kernel computations at the boundaries of the constants-only solver. -/
namespace JCA.Constants.Examples
open Pattern Colouring

abbrev rank : Bool → Nat := fun _ => 0
def only : ∀ s, rank s = 0 := fun _ => rfl
def K : Pair rank := ⟨true,false,rfl,rfl,by decide⟩
def letters := [false,true]

theorem full (s : Bool) : s ∈ letters := by cases s <;> simp [letters]

def either (s : Bool) : Constraint rank (Fin 1) := [pin (atom s rfl) 0]
def free (_ : Bool) : Constraint rank (Fin 1) := []

/-- Each premise has its own witness, even under an all-universal prefix. -/
theorem independent : HasPrefixAnswer (fun _ => True) either free :=
  (solve_iff only letters _ letters either free full full K.light).mp (by decide)

theorem disjoint : ¬∃ g, ∀ s, Holds (either s) g := by
  rintro ⟨g,ok⟩
  have eq (s : Bool) : g 0 = atom (rank := rank) s rfl := by
    simpa [either,Holds,pin,eval] using ok s
  exact K.different ((eq true).symm.trans (eq false))

/-- Relevance forbids discarding the row whose premise contradicts x = a. -/
theorem relevant :
    ¬HasAnswer (fun s : Bool => if s then free s else either s)
      (fun s : Bool => if s then either s else free s) := by
  rw [← solve_plain only letters letters _ _ full full K.light]
  decide

def always (_ : Unit) : Constraint rank (Fin 2) := []
def equal (_ : Unit) : Constraint rank (Fin 2) := [⟨.hole 0,.hole 1⟩]

theorem copy : HasPrefixAnswer (fun i => i = 0) always equal :=
  (solve_iff only letters _ [()] always equal full (by simp) K.light).mp (by decide)

theorem no_lookahead : ¬HasPrefixAnswer (fun i => i = 1) always equal := by
  rw [← solve_iff only letters _ [()] _ _ full (by simp) K.light]
  decide

-- With one constant even two universal inputs coincide.
example :
    (solve (rank := fun _ : Unit => 0) (fun _ => rfl) [()]
      (fun _ => True) [()] (fun _ => [])
      (fun _ => [⟨.hole (0 : Fin 2),.hole 1⟩])).map List.length = some 0 := by decide

def test {n m : Nat} (G : Graph n m) (k : Nat) :=
  (solve only letters (fun i => i.val < k) (rows m) (K.D G k) (K.C k n)).map List.length

def loop : Graph 1 1 := ⟨fun _ => 0,fun _ => 0⟩
def link : Graph 2 1 := ⟨fun _ => 0,fun _ => 1⟩
def empty : Graph 0 0 := ⟨Fin.elim0,Fin.elim0⟩

example : test empty 0 = some 0 := by decide
example : test loop 3 = none := by decide
example : test link 1 = none := by decide
example : test link 3 = some 2 := by decide

end JCA.Constants.Examples

import JCA.TreeTest.Bounds
import JCA.Chains.Output

/- Simultaneous tests may use unrelated automata. They constrain one
   substitution into the same original alphabet of constants. -/
namespace JCA.TreeTest
open Chains

structure Family (I C X : Type) where
  goals : Binary.Cover I
  constants : Binary.Cover C
  variables : Binary.Cover X
  base : C
  state : I → Type
  machine : ∀ i, Machine C (state i)
  eqState : ∀ i, DecidableEq (state i)
  target : ∀ i, state i
  term : I → Term C X

namespace Family
variable {I C X : Type} (F : Family I C X)

def Accepts (d : X → Data C) :=
  ∀ i, (F.machine i).eval (value d (F.term i)) = F.target i

def goal (i : I) : Goal C X :=
  letI := F.eqState i
  (F.machine i).test (F.target i) (F.term i)

def system := Goal.system F.goals F.constants F.variables F.base F.goal

theorem solves_iff (d : X → Data C) : F.system.Solves d ↔ F.Accepts d := by
  refine forall_congr' fun i => ?_
  letI := F.eqState i
  exact (F.machine i).test_iff _ _ _

def width (i : I) := (F.machine i).testBound (F.term i)

def size := Goal.size F.goals F.constants F.variables

def input (n : Nat) (bound : ∀ i, F.width i ≤ n) : F.system.Input (F.size n) :=
  Goal.bundle F.goals F.constants F.variables F.base F.goal
    (fun i => letI := F.eqState i; (F.machine i).testInput (F.target i) (F.term i)) n bound

variable [DecidableEq I] [DecidableEq C]

theorem reduction :
    HasAnswer F.system.compile.D F.system.compile.C ↔ ∃ d, F.Accepts d :=
  F.system.reduction.trans (exists_congr F.solves_iff)

/-- A single circuit for all eight sides of the two binary implications.
    The local width counts state tags, rules and the written input term. -/
theorem output (n : Nat) (bound : ∀ i, F.width i ≤ n) :
    ∃ m ≤ Binary.Problem.Index.graphBound (Chains.System.chainBound (F.size n + 1)),
      ∃ c : Binary.Graph.Circuit (F.system.augment.target none).Var m,
        c.outputs.length = 8 ∧ Output.Displays c F.system.compile.D F.system.compile.C :=
  (F.input n bound).output

end Family
end JCA.TreeTest

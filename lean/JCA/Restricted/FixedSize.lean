import JCA.Restricted.Disjoint
import JCA.Restricted.Exact

namespace JCA.Restricted.Separate
open Programs

variable {J Z X : Type} [DecidableEq J] [DecidableEq Z] [DecidableEq X]
    (M : Chains.System J Z X) (x : X)

/-- With the source system fixed, the number of parameters, every
    arity and both consumer declarations are independent of the input. -/
theorem fixed (u v : Chains.Data Z) (i : Bool) :
    (instanceOf M x u).rank = (instanceOf M x v).rank ∧
    (instanceOf M x u).U i = (instanceOf M x v).U i ∧
    (instanceOf M x u).beta i = (instanceOf M x v).beta i ∧
    (instanceOf M x u).gamma i = (instanceOf M x v).gamma i :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem raw (w : Chains.Data Z) :
    let P := instanceOf M x w
    HasPrefixAnswer P.univ P.premise P.conclusion ↔ ∃ d, M.Solves d ∧ d x = w :=
  (Equivalence.raw Tagged.alphabet (fun _ _ => False) (fun _ => True) _).trans
    (pinned M x w _ _).2.2

end JCA.Restricted.Separate

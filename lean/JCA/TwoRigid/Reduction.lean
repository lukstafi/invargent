import JCA.TwoRigid.Assignments
import JCA.TwoRigid.Rules
import JCA.TwoRigid.Stacks

namespace JCA.TwoRigid
open Chains
variable {C S : Type}

namespace Spec
variable (P : Spec C S) (x : Data C)

/-- Two rigid equations, with a common left side. The hypotheses
    are ground, independent of x and local to each equation. -/
def system : Chains.System Bool (Symbol C S) Name where
  goals := Counter.pair
  constants := P.symbols
  variables := names
  base := .guard
  rules := P.rules
  lhs _ := pack var names.items
  rhs side := pack (P.rhs x side) names.items

theorem system_iff (d : Name → Raw C S) : (P.system x).Solves d ↔ P.Conditions x d := by
  unfold Chains.System.Solves Conditions
  apply forall_congr'
  intro side
  change Equates (P.rules side) (value d (pack var names.items))
    (value d (pack (P.rhs x side) names.items)) ↔ _
  rw [P.equates_iff,P.packed]
  exact ⟨fun h i => h i (names.complete i),fun h i _ => h i⟩

theorem reduction : (∃ d, (P.system x).Solves d) ↔ P.Fits x :=
  (exists_congr (P.system_iff x)).trans (P.assignments x)

end Spec

namespace Log
open Stacks StackLog
variable {Q A : Type} [DecidableEq A] (M : List (Edge Q A)) (qs : Binary.Cover Q)
    (as : Binary.Cover A) (x z : Config Q A)

def system := (spec M qs as z).system (record M x)

theorem reduction : (∃ d, (system M qs as x z).Solves d) ↔ Stacks.Run M x z :=
  ((spec M qs as z).reduction _).trans (fits M qs as z x)

end Log

end JCA.TwoRigid

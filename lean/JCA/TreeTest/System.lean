import JCA.TreeTest.Test

/- Systems can mix machine types and ordinary equations. Each goal has
   its own hypotheses and all goals share the same assignment. -/
namespace JCA.TreeTest.Goal
open Chains

variable {I C X : Type}

def system (goals : Binary.Cover I) (constants : Binary.Cover C)
    (variables : Binary.Cover X) (base : C) (G : I → Goal C X) : Chains.System I C X where
  goals := goals
  constants := constants
  variables := variables
  base := base
  rules := fun i => (G i).rules
  lhs := fun i => (G i).lhs
  rhs := fun i => (G i).rhs

theorem system_iff (goals : Binary.Cover I) (constants : Binary.Cover C)
    (variables : Binary.Cover X) (base : C) (G : I → Goal C X) (d : X → Data C) :
    (system goals constants variables base G).Solves d ↔ ∀ i, (G i).Holds d :=
  Iff.rfl

end JCA.TreeTest.Goal

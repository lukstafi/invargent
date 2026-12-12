import JCA.Certificate.Bounds

namespace JCA.Certificate
open Pattern
variable {S : Type} {rank : S → Nat} {n : Nat}

/-- The rebuilt term retains every inspected constructor. Each omitted
    subtree may use any subset of its original variables. Evaluation at
    the new input values agrees with shrinking the original value. -/
structure Rebuild (μ : Bodies rank n) (M : List (Term rank n)) where
  change : Term rank n → Term rank n
  ν : Bodies rank n
  shrink : Term rank n → Term rank n
  hole : ∀ x, change (.hole x) = .hole x
  node : ∀ {g : S} {args : Fin (rank g) → Term rank n}, Pattern.node g args ∈ M →
    change (.node g args) = .node g (fun i => change (args i))
  scope : ∀ {x t}, occurs x (change t) → occurs x t
  eval : ∀ t, (change t).sub ν = shrink (t.sub μ)
  rigid : ∀ x, shrink (.hole x) = .hole x
  inputs : ∀ x, ν x = shrink (μ x)

/-- One shared node for each inspected term and each variable. Every
    outgoing edge and every root can start a new generator problem. -/
def rebuildBound (n m r : Nat) := m + n + (m*r + n)*(m+n+1)

end JCA.Certificate

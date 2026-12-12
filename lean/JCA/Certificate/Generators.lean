import JCA.Certificate.Generators.Graph
import JCA.Certificate.Generators.Controls

namespace JCA.Certificate
open Generators
variable {S : Type} {rank : S → Nat} {n : Nat}

/-- Sharing stage of FSCD prop:certificate. For m recorded raw terms,
    n available variable names and maximum arity r, reconstruction uses
    at most m + n + (mr + n)(m + n + 1) nodes for the entire strategy.
    The same transformation works for every choice of strategy roots. -/
theorem rebuild (z : Zero rank) (μ : Bodies rank n) (M : List (Term rank n))
    {r : Nat} (arity : ∀ g, rank g ≤ r) :
    ∃ R : Rebuild μ M, ∀ B : Bodies rank n,
      Small (fun i => R.change (B i)) (rebuildBound n M.length r) := by
  refine ⟨reconstruction z μ M,fun B => ?_⟩
  exact ⟨Generators.graph z μ M B, graph_closed z μ M B, graph_roots z μ M B,
    graph_bound z μ M B arity⟩

end JCA.Certificate

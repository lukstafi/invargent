import JCA.Repeated.Literal
import JCA.Repeated.Diagonal

namespace JCA.Repeated.Universal
open Interpreter Stacks History Rigid

/-- Five fixed simultaneous rigid equations over one binary constructor
    and constants. The third variable is pinned to an injective ground
    code of the program and the initial configuration. -/
theorem pinned :
    ∃ C : Type, ∃ F : Chains.System Rigid.Index C (Option Bool),
      ∃ code : Instance → Chains.Data C,
        (∀ x y, code x = code y → x = y) ∧
        (∀ x, Rigid.size (code x) = 11 + 2 * length x) ∧
        (∀ x, (∃ d, F.Solves d ∧ d none = code x) ↔ accepts x) ∧
        Lower (fun x => ∃ d, F.Solves d ∧ d none = code x) := by
  let F := Rigid.parameter E.diagram (glyphs controls symbols) (letters controls symbols)
    (states controls symbols) .last .last
  have same (x : Instance) : (∃ d, F.Solves d ∧ d none = tree x) ↔ accepts x :=
    (Rigid.parameter_iff E.diagram _ _ _ _ _ (start x)).trans (fixed_shift x.1 x.2)
  exact ⟨_,F,tree,fun _ _ h => tree_inj h,tree_size,same,diagonal same⟩

end JCA.Repeated.Universal

import JCA.Chains.Tuple

namespace JCA.Chains.System
variable {I C X : Type} [DecidableEq I] [DecidableEq C]
    (R : System I C X) (first i : I)

theorem lift_test {s t : Data C} (h : Equates (R.rules i) s t) :
    R.Conv first .test (copy i s) (copy i t) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact .trans ih jh
  | hyp e h => exact R.use_rule first (r := .use i e) h rfl
  | fork _ _ ih jh => exact fork_congr ih jh

theorem collapse (t : Data C) :
    R.Conv first .colour (copy i t) (atom i R.base) := by
  induction t with
  | leaf c => exact R.use_rule first (r := .drop i c) trivial rfl
  | fork l r ih jh =>
    exact .trans (fork_congr ih jh) (R.use_rule first (r := .squash i) trivial rfl)

theorem synchronize (t : Data C) :
    R.Conv first .synchronize (copy i t) (copy first t) := by
  induction t with
  | leaf c => exact R.use_rule first (r := .forget i c) trivial rfl
  | fork l r ih jh => exact fork_congr ih jh

/-- A single source substitution, copied independently into each
    colour, solves all three goals under their respective hypotheses. -/
theorem forward {d : X → Data C} (h : R.Solves d) :
    (R.target first).Solves (copies d) := by
  apply (R.components_iff first _).mpr
  refine ⟨?_,fun p => R.collapse first p.1 (d p.2),fun p => R.synchronize first p.1 (d p.2)⟩
  intro j
  rw [sub_paint,sub_paint]
  exact R.lift_test first j (h j)

end JCA.Chains.System

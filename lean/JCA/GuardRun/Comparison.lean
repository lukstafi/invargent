import JCA.GuardRun.Weight
import JCA.DAG.EqualityRun

namespace JCA.GuardRun
open Words DAG
variable {A X B : Type} [DecidableEq A] [DecidableEq X] [DecidableEq B]

/-- Only atomic sum and pair equality use constant work. Both word
    comparisons here are explicit scans. -/
def guardEq (g h : Guard A X B) :
    Run (decide (g = h)) (2*(g.lhs.length + g.rhs.length) + 5) :=
  let cond := Run.unit (decide (g.cond = h.cond))
  let words := (Run.same g.lhs h.lhs).conj (Run.same g.rhs h.rhs)
  (cond.conj words).change (by
    apply Bool.eq_iff_iff.mpr
    cases g; cases h; simp [and_assoc]) |>.weaken
      (by simp only [probeCost,scanCost]; omega)

private def different {x y : GuardVar A X B} (ne : x ≠ y) :
    Run (x == y) (8 * weight x) :=
  (Run.unit false).change (by apply Bool.eq_iff_iff.mpr; simp [ne]) |>.weaken
    (by have := positive x; omega)

/-- Each comparison is charged to the name on the pool side. Opposite
    tags stop immediately. Each list scan costs at most twice the
    left payload length plus one. -/
def compareName (x y : GuardVar A X B) : Run (x == y) (8 * weight x) := by
  cases x <;> cases y
  all_goals try exact different (by intro h; contradiction)
  · rename_i x y
    exact (Run.unit (decide (x = y))).visit.change
      (by apply Bool.eq_iff_iff.mpr; simp) |>.weaken (by simp [weight])
  · rename_i x y
    exact (Run.unit (decide (x = y))).visit.change
      (by apply Bool.eq_iff_iff.mpr; simp) |>.weaken (by simp [weight])
  · rename_i x y
    exact (Run.unit (decide (x = y))).visit.change
      (by apply Bool.eq_iff_iff.mpr; simp) |>.weaken (by simp [weight])
  · rename_i c d
    exact (Run.same c d).visit.change
      (by apply Bool.eq_iff_iff.mpr; simp) |>.weaken (by simp [weight,probeCost,scanCost]; omega)
  · rename_i g h
    exact (guardEq g h).visit.change
      (by apply Bool.eq_iff_iff.mpr; simp) |>.weaken (by simp [weight]; omega)
  · rename_i g s h t
    exact ((guardEq g h).conj (Run.unit (decide (s = t)))).visit.change
      (by apply Bool.eq_iff_iff.mpr; simp) |>.weaken (by simp [weight]; omega)

end JCA.GuardRun

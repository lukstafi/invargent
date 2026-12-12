import InvarGenT.Rational.Algebra

namespace InvarGenT.Rational

/-- Every positive radius admits a finer rational mesh. This is the
    extra Archimedean hypothesis used for strict nonlinear tests. -/
def Axis.Archimedean (A : Axis) :=
  ∀ ε, ¬ A.le ε (A.cast 0) → ∃ d : Int, 0 < d ∧ A.le (A.cast 1) (A.mul d ε)

namespace Quad

private theorem both_positive {x : Quad} (pos : ¬ le x (int 0)) :
    ∃ n, 0 < (turn n x).a ∧ 0 < (turn n x).b := by
  obtain ⟨n,h⟩ := (total _ _).resolve_left pos
  rw [turn_zero] at h
  have no : ¬ Below (turn n x) (int 0) := fun bad => pos ⟨n,by rw [turn_zero]; exact bad⟩
  refine ⟨n+1,?_⟩
  simp only [Below,int,turn,step] at *
  omega

theorem big_multiple {x : Quad} (pos : ¬ le x (int 0)) (y : Quad) :
    ∃ d : Int, 0 < d ∧ le y (scale d x) := by
  obtain ⟨n,a,b⟩ := both_positive pos
  let d := max 1 (max (turn n y).a (turn n y).b)
  have dp : 0 < d := by unfold d; omega
  refine ⟨d,dp,n,?_⟩
  rw [turn_scale]
  have first := Int.mul_le_mul_of_nonneg_left (show 1 ≤ (turn n x).a from a) (Int.le_of_lt dp)
  have second := Int.mul_le_mul_of_nonneg_left (show 1 ≤ (turn n x).b from b) (Int.le_of_lt dp)
  simp only [Below,scale]
  unfold d at *
  omega

end Quad

namespace Q2
open Quad

theorem archimedean : model.Archimedean := by
  intro ε
  refine Quotient.inductionOn ε ?_
  intro a
  change ¬ Ratio.le a (.whole (int 0)) →
    ∃ d : Int, 0 < d ∧ Ratio.le (.whole (int 1)) (a.smul d)
  simp only [Ratio.le,Ratio.whole,Ratio.smul,scale_one,scale_int,Int.mul_zero,Int.mul_one]
  exact fun pos => big_multiple pos _

end Q2
end InvarGenT.Rational

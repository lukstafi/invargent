import InvarGenT.Rational.Numbers

namespace InvarGenT.Rational

private theorem even_of_square {n k : Int} (eq : n*n = 2*k) : n = 2*(n/2) := by
  have mod_eq : (n*n)%2 = (2*k)%2 := congrArg (· % 2) eq
  rw [Int.mul_emod_right,Int.mul_emod] at mod_eq
  by_cases h : n % 2 = 0
  · omega
  · rw [show n % 2 = 1 from by omega] at mod_eq
    contradiction

private theorem halve {n d : Int} (eq : n*n = 2*(d*d)) :
    d*d = 2*((n/2)*(n/2)) := by
  have h : n*n = 2*(2*((n/2)*(n/2))) := by
    calc
      _ = (2*(n/2))*(2*(n/2)) := congrArg (fun x => x*x) (even_of_square eq)
      _ = _ := by rw [Int.mul_assoc,Int.mul_left_comm (n/2)]
  omega

theorem no_square_two (n d : Int) (pos : 0 < d) (eq : n*n = 2*(d*d)) : False := by
  have even := even_of_square (halve eq)
  exact no_square_two (n/2) (d/2) (by omega) (halve (halve eq))
termination_by d.toNat
decreasing_by omega

namespace Numbers
variable (A : Numbers)

/-- A square root of two in the larger axis cannot live in its rational
    submodel. The proof needs no completeness property of the axis. -/
theorem irrational {x : A.V} (root : A.prod x x = A.cast 2) : ¬ A.Fraction x := by
  rintro ⟨d,hd,n,eq⟩
  have h : A.cast (n*n) = A.cast (2*(d*d)) := by
    rw [← A.mul_cast,← A.prod_cast,← eq,A.prod_scaled,root,A.mul_cast,Int.mul_comm _ 2]
  exact no_square_two _ _ hd (Int.le_antisymm
    ((A.cast_le _ _).mp (by rw [h]; apply A.refl))
    ((A.cast_le _ _).mp (by rw [h]; apply A.refl)))

theorem no_rational_root (q : A.Q.V) :
    A.fractions.prod q q ≠ A.fractions.cast 2 :=
  fun eq => A.irrational (x := A.embed q) (congrArg A.embed eq) (A.rational q)

/-- The order law needed to discharge square nonnegativity. -/
def Positive :=
  ∀ x y, A.le (A.cast 0) x → A.le (A.cast 0) y → A.le (A.cast 0) (A.prod x y)

theorem square_nonnegative (order : A.Positive) (x : A.V) :
    A.le (A.cast 0) (A.prod x x) := by
  rcases A.total (A.cast 0) x with pos | neg
  · exact order _ _ pos pos
  · have h := (A.reverse (A.cast 0) x).mpr neg
    rw [A.neg_cast,Int.neg_zero] at h
    have p := order _ _ h h
    rw [Axis.neg,A.prod_scaled,show (-1 : Int) * -1 = 1 by decide,A.mul_one] at p
    exact p

end Numbers
end InvarGenT.Rational

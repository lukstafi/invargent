import InvarGenT.Rational.Axis

namespace InvarGenT.Rational.Axis
variable (A : Axis)

/-- Rational values inside the larger number sort. -/
def Fraction (x : A.V) := ∃ d : Int, 0 < d ∧ ∃ n, A.mul d x = A.cast n

theorem cast_fraction (i : Int) : A.Fraction (A.cast i) :=
  ⟨1,by decide,i,A.mul_one _⟩

theorem add_fraction {x y : A.V} (hx : A.Fraction x) (hy : A.Fraction y) :
    A.Fraction (A.add x y) := by
  obtain ⟨d,hd,n,en⟩ := hx
  obtain ⟨e,he,m,em⟩ := hy
  refine ⟨d*e,Int.mul_pos hd he,e*n+d*m,?_⟩
  rw [A.mul_add,← A.mul_mul,← A.mul_mul,A.mul_swap d e x,en,em,A.mul_cast,
    A.mul_cast,A.cast_add]

theorem mul_fraction (k : Int) {x : A.V} (hx : A.Fraction x) : A.Fraction (A.mul k x) := by
  obtain ⟨d,hd,n,en⟩ := hx
  exact ⟨d,hd,k*n,by rw [A.mul_swap,en,A.mul_cast]⟩

theorem div_fraction {k : Int} (hk : 0 < k) {x : A.V} (hx : A.Fraction x) :
    A.Fraction (A.divide k x) := by
  obtain ⟨d,hd,n,en⟩ := hx
  exact ⟨d*k,Int.mul_pos hd hk,n,by rw [← A.mul_mul,A.divisible hk,en]⟩

def Q : Axis where
  V := {x : A.V // A.Fraction x}
  le x y := A.le x.val y.val
  refl _ := A.refl _
  trans := fun h h' => A.trans h h'
  total _ _ := A.total _ _
  antisymm := fun h h' => Subtype.ext (A.antisymm h h')
  cast i := ⟨A.cast i,A.cast_fraction i⟩
  cast_le := A.cast_le
  add x y := ⟨A.add x.val y.val,A.add_fraction x.property y.property⟩
  assoc _ _ _ := Subtype.ext (A.assoc _ _ _)
  comm _ _ := Subtype.ext (A.comm _ _)
  zero _ := Subtype.ext (A.zero _)
  cast_add _ _ := Subtype.ext (A.cast_add _ _)
  translate _ _ _ := A.translate _ _ _
  mul k x := ⟨A.mul k x.val,A.mul_fraction k x.property⟩
  mul_zero _ := Subtype.ext (A.mul_zero _)
  mul_one _ := Subtype.ext (A.mul_one _)
  mul_add _ _ _ := Subtype.ext (A.mul_add _ _ _)
  add_mul _ _ _ := Subtype.ext (A.add_mul _ _ _)
  mul_mul _ _ _ := Subtype.ext (A.mul_mul _ _ _)
  mul_cast _ _ := Subtype.ext (A.mul_cast _ _)
  scale := fun h _ _ => A.scale h _ _
  divide k x := if hk : 0 < k then
      ⟨A.divide k x.val,A.div_fraction hk x.property⟩
    else ⟨A.cast 0,A.cast_fraction 0⟩
  divisible := by
    intro i hi x
    rw [dif_pos hi]
    exact Subtype.ext (A.divisible hi _)
  ceil x := A.ceil x.val
  ceil_le _ _ := A.ceil_le _ _

def embed (q : A.Q.V) : A.V := Subtype.val q

theorem rational (q : A.Q.V) : A.Fraction (A.embed q) := Subtype.property q

theorem embed_injective {x y : A.Q.V} : A.embed x = A.embed y ↔ x = y :=
  ⟨Subtype.ext,congrArg _⟩

/-- Every value in the restricted sort is represented by a numerator
    and a strictly positive denominator. -/
theorem represented (q : A.Q.V) : ∃ n d : Int, 0 < d ∧ A.embed q = A.divide d (A.cast n) := by
  obtain ⟨d,hd,n,eq⟩ := A.rational q
  refine ⟨n,d,hd,A.antisymm ((A.scale hd _ _).mp ?_) ((A.scale hd _ _).mp ?_)⟩ <;>
    rw [eq,A.divisible hd] <;> apply A.refl

/-- This characterization is independent of the representation of
    fractions. Equalities are exactly those of cross multiplication. -/
theorem fraction_eq {n m d e : Int} (hd : 0 < d) (he : 0 < e) :
    A.divide d (A.cast n) = A.divide e (A.cast m) ↔ e*n = d*m := by
  have scale_eq (x y : A.V) :
      x = y ↔ A.mul (d*e) x = A.mul (d*e) y := by
    have pos := Int.mul_pos hd he
    exact ⟨congrArg _,fun h => A.antisymm ((A.scale pos _ _).mp (by rw [h]; apply A.refl))
      ((A.scale pos _ _).mp (by rw [h]; apply A.refl))⟩
  rw [scale_eq,← A.mul_mul,← A.mul_mul,A.mul_swap d e (A.divide d _),
    A.divisible hd,A.divisible he,A.mul_cast,A.mul_cast]
  exact ⟨fun h => Int.le_antisymm ((A.cast_le _ _).mp (by rw [h]; apply A.refl))
    ((A.cast_le _ _).mp (by rw [h]; apply A.refl)),congrArg _⟩

end InvarGenT.Rational.Axis

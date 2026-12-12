import InvarGenT.Rational.Subsort

namespace InvarGenT.Rational

/-- Multiplication is used to interpret polynomial terms. Its order
    properties are separate from the additive transfer theorem. -/
structure Numbers extends Axis where
  prod : V → V → V
  prod_comm : ∀ x y, prod x y = prod y x
  prod_assoc : ∀ x y z, prod (prod x y) z = prod x (prod y z)
  distribute : ∀ x y z, prod x (add y z) = add (prod x y) (prod x z)
  prod_cast : ∀ i x, prod (cast i) x = mul i x

namespace Numbers
variable (A : Numbers)

theorem distributes (x y z : A.V) :
    A.prod (A.add x y) z = A.add (A.prod x z) (A.prod y z) := by
  rw [A.prod_comm,A.distribute,A.prod_comm z x,A.prod_comm z y]

theorem prod_mul (i : Int) (x y : A.V) :
    A.prod (A.mul i x) y = A.mul i (A.prod x y) := by
  rw [← A.prod_cast,A.prod_assoc,A.prod_cast]

theorem prod_mul_right (i : Int) (x y : A.V) :
    A.prod x (A.mul i y) = A.mul i (A.prod x y) := by
  rw [A.prod_comm,A.prod_mul,A.prod_comm y x]

theorem prod_scaled (i j : Int) (x y : A.V) :
    A.prod (A.mul i x) (A.mul j y) = A.mul (i*j) (A.prod x y) := by
  rw [A.prod_mul,A.prod_mul_right,A.mul_mul]

theorem prod_zero (x : A.V) : A.prod x (A.cast 0) = A.cast 0 := by
  rw [A.prod_comm,A.prod_cast,A.mul_zero]

theorem prod_one (x : A.V) : A.prod x (A.cast 1) = x := by
  rw [A.prod_comm,A.prod_cast,A.mul_one]

theorem prod_fraction {x y : A.V} (a : A.Fraction x) (b : A.Fraction y) :
    A.Fraction (A.prod x y) := by
  obtain ⟨d,hd,n,en⟩ := a
  obtain ⟨e,he,m,em⟩ := b
  exact ⟨d*e,Int.mul_pos hd he,n*m,
    by rw [← A.prod_scaled,en,em,A.prod_cast,A.mul_cast]⟩

def fractions : Numbers where
  toAxis := A.Q
  prod x y := ⟨A.prod x.val y.val,A.prod_fraction x.property y.property⟩
  prod_comm _ _ := Subtype.ext (A.prod_comm _ _)
  prod_assoc _ _ _ := Subtype.ext (A.prod_assoc _ _ _)
  distribute _ _ _ := Subtype.ext (A.distribute _ _ _)
  prod_cast _ _ := Subtype.ext (A.prod_cast _ _)

@[simp] theorem embed_prod (x y : A.Q.V) :
    A.embed (A.fractions.prod x y) = A.prod (A.embed x) (A.embed y) := rfl

@[simp] theorem embed_add (x y : A.Q.V) :
    A.embed (A.Q.add x y) = A.add (A.embed x) (A.embed y) := rfl

@[simp] theorem embed_div {d : Int} (pos : 0 < d) (x : A.Q.V) :
    A.embed (A.Q.divide d x) = A.divide d (A.embed x) := by
  simp [Axis.Q,Axis.embed,pos]

end Numbers
end InvarGenT.Rational

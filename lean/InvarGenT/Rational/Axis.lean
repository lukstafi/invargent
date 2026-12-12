import Std

namespace InvarGenT.Rational

/-- The additive operations needed on SMT Real. Integer multiples suffice
    after clearing denominators. The ceiling law ties the two sorts together. -/
structure Axis where
  V : Type
  le : V → V → Prop
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
  total : ∀ x y, le x y ∨ le y x
  antisymm : ∀ {x y}, le x y → le y x → x = y
  cast : Int → V
  cast_le : ∀ i j, le (cast i) (cast j) ↔ i ≤ j
  add : V → V → V
  assoc : ∀ x y z, add (add x y) z = add x (add y z)
  comm : ∀ x y, add x y = add y x
  zero : ∀ x, add x (cast 0) = x
  cast_add : ∀ i j, add (cast i) (cast j) = cast (i+j)
  translate : ∀ x y z, le (add x z) (add y z) ↔ le x y
  mul : Int → V → V
  mul_zero : ∀ x, mul 0 x = cast 0
  mul_one : ∀ x, mul 1 x = x
  mul_add : ∀ i x y, mul i (add x y) = add (mul i x) (mul i y)
  add_mul : ∀ i j x, mul (i+j) x = add (mul i x) (mul j x)
  mul_mul : ∀ i j x, mul i (mul j x) = mul (i*j) x
  mul_cast : ∀ i j, mul i (cast j) = cast (i*j)
  scale : ∀ {i : Int}, 0 < i → ∀ x y, le (mul i x) (mul i y) ↔ le x y
  divide : Int → V → V
  divisible : ∀ {i : Int}, 0 < i → ∀ x, mul i (divide i x) = x
  ceil : V → Int
  ceil_le : ∀ x i, le x (cast i) ↔ ceil x ≤ i

namespace Axis
variable (A : Axis)

def neg := A.mul (-1)

theorem left_comm (x y z : A.V) : A.add x (A.add y z) = A.add y (A.add x z) := by
  rw [← A.assoc,← A.assoc,A.comm x y]

theorem exchange (x y z t : A.V) :
    A.add (A.add x y) (A.add z t) = A.add (A.add x z) (A.add y t) := by
  rw [A.assoc,A.left_comm y z,← A.assoc]

theorem zero_left (x : A.V) : A.add (A.cast 0) x = x := by rw [A.comm,A.zero]

theorem add_neg (x : A.V) : A.add x (A.neg x) = A.cast 0 := by
  have h := A.add_mul 1 (-1) x
  rw [show (1 : Int) + -1 = 0 by decide,A.mul_zero,A.mul_one] at h
  exact h.symm

theorem neg_cast (i : Int) : A.neg (A.cast i) = A.cast (-i) := by
  simp [neg,A.mul_cast]

theorem neg_neg (x : A.V) : A.neg (A.neg x) = x := by
  rw [neg,A.mul_mul,show (-1 : Int) * -1 = 1 by decide,A.mul_one]

theorem mul_swap (i j : Int) (x : A.V) :
    A.mul i (A.mul j x) = A.mul j (A.mul i x) := by
  rw [A.mul_mul,A.mul_mul,Int.mul_comm i j]

theorem neg_mul (i : Int) (x : A.V) : A.neg (A.mul i x) = A.mul (-i) x := by
  simp [neg,A.mul_mul]

theorem shift (x y z : A.V) :
    A.le (A.add x y) z ↔ A.le x (A.add z (A.neg y)) := by
  rw [← A.translate _ _ (A.neg y),A.assoc,A.add_neg,A.zero]

theorem shift_right (x y z : A.V) :
    A.le x (A.add y z) ↔ A.le (A.add x (A.neg z)) y := by
  rw [A.shift,A.neg_neg]

theorem reverse (x y : A.V) : A.le (A.neg x) (A.neg y) ↔ A.le y x := by
  rw [← A.translate _ _ (A.add x y)]
  have cancel (s t : A.V) : A.add (A.neg s) (A.add s t) = t := by
    rw [← A.assoc,A.comm (A.neg s),A.add_neg,A.zero_left]
  rw [cancel,A.comm x y,cancel]

theorem compare (x y u v : A.V) :
    A.le (A.add x u) (A.add y v) ↔ A.le (A.add x (A.neg y)) (A.add v (A.neg u)) := by
  rw [A.comm y v,A.shift_right,A.assoc,A.comm u,← A.assoc x (A.neg y) u,A.shift]

theorem strict_of_not {x y : A.V} (h : ¬ A.le x y) : A.le y x :=
  (A.total x y).resolve_left h

theorem strict_right {x y z : A.V} (h : ¬ A.le y x) (h' : A.le y z) : ¬ A.le z x :=
  fun no => h (A.trans h' no)

theorem strict_left {x y z : A.V} (h : A.le x y) (h' : ¬ A.le z y) : ¬ A.le z x :=
  fun no => h' (A.trans no h)

theorem dense {x y : A.V} (h : ¬ A.le y x) : ∃ z, ¬ A.le z x ∧ ¬ A.le y z := by
  have twice (v : A.V) : A.mul 2 v = A.add v v := by
    simpa [A.mul_one] using A.add_mul 1 1 v
  refine ⟨A.divide 2 (A.add x y),?_,?_⟩
  · rw [← A.scale (show (0 : Int) < 2 by decide),A.divisible (by decide),twice,A.comm x y,
      A.translate]
    exact h
  · rw [← A.scale (show (0 : Int) < 2 by decide),A.divisible (by decide),twice,A.translate]
    exact h

theorem above (x : A.V) : ∃ y, ¬ A.le y x := by
  refine ⟨A.add (A.cast 1) x,?_⟩
  have no : ¬ A.le (A.add (A.cast 1) x) (A.add (A.cast 0) x) := by
    rw [A.translate,A.cast_le]; decide
  rwa [A.zero_left] at no

theorem below (x : A.V) : ∃ y, ¬ A.le x y := by
  obtain ⟨y,hy⟩ := A.above (A.neg x)
  exact ⟨A.neg y,by rw [← A.reverse,A.neg_neg]; exact hy⟩

end Axis
end InvarGenT.Rational

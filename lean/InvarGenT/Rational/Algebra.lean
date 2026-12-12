import InvarGenT.Rational.Ordered
import InvarGenT.Rational.Irrational

namespace InvarGenT.Rational.Q2
open Quad

theorem add_assoc (x y z : Q2) : add (add x y) z = add x (add y z) := by
  refine Quotient.inductionOn₃ x y z ?_
  intro a b c
  change put ((a.add b).add c) = put (a.add (b.add c))
  apply same <;> simp only [Ratio.add,Int.mul_assoc,scale_add,Quad.assoc,
    scale_scale,Int.mul_left_comm,Int.mul_comm]

theorem add_comm (x y : Q2) : add x y = add y x := by
  refine Quotient.inductionOn₂ x y ?_
  intro a b
  change put (a.add b) = put (b.add a)
  exact same (Int.mul_comm _ _) (Quad.comm _ _)

theorem add_zero (x : Q2) : add x (cast 0) = x := by
  refine Quotient.inductionOn x ?_
  intro a
  change put (a.add (.whole (int 0))) = put a
  apply same <;> simp [Ratio.add,Ratio.whole,scale_int,scale_one,Quad.zero]

theorem cast_add (i j : Int) : add (cast i) (cast j) = cast (i+j) := by
  change put ((Ratio.whole (int i)).add (.whole (int j))) = put (.whole (int (i+j)))
  apply same <;> simp [Ratio.add,Ratio.whole,scale_one,Quad.add_int]

theorem mul_zero (x : Q2) : mul 0 x = cast 0 := by
  refine Quotient.inductionOn x ?_
  intro a
  change put (a.smul 0) = put (.whole (int 0))
  apply eq
  simp [Ratio.equiv,Ratio.smul,Ratio.whole,scale_one,scale_zero,scale_int]

theorem mul_one (x : Q2) : mul 1 x = x := by
  refine Quotient.inductionOn x ?_
  intro a
  exact same (x := a.smul 1) (y := a) rfl (scale_one _)

theorem mul_add (i : Int) (x y : Q2) : mul i (add x y) = add (mul i x) (mul i y) := by
  refine Quotient.inductionOn₂ x y ?_
  intro a b
  change put ((a.add b).smul i) = put ((a.smul i).add (b.smul i))
  apply same
  · rfl
  · simp only [Ratio.add,Ratio.smul,scale_add,scale_scale,Int.mul_comm]

theorem add_mul (i j : Int) (x : Q2) : mul (i+j) x = add (mul i x) (mul j x) := by
  refine Quotient.inductionOn x ?_
  intro a
  change put (a.smul (i+j)) = put ((a.smul i).add (a.smul j))
  apply eq
  simp only [Ratio.equiv,Ratio.smul,Ratio.add,add_scale,scale_add,scale_scale,Int.mul_assoc]

theorem mul_mul (i j : Int) (x : Q2) : mul i (mul j x) = mul (i*j) x := by
  refine Quotient.inductionOn x ?_
  intro a
  exact same (x := (a.smul j).smul i) (y := a.smul (i*j)) rfl (scale_scale _ _ _)

theorem mul_cast (i j : Int) : mul i (cast j) = cast (i*j) :=
  same (x := (Ratio.whole (int j)).smul i) (y := .whole (int (i*j))) rfl (scale_int _ _)

theorem divisible {i : Int} (pos : 0 < i) (x : Q2) : mul i (divide i x) = x := by
  refine Quotient.inductionOn x ?_
  intro a
  change put ((a.divide i).smul i) = put a
  apply eq
  simp only [Ratio.equiv,Ratio.smul,Ratio.divide,dif_pos pos,scale_scale,Int.mul_comm]

theorem prod_comm (x y : Q2) : prod x y = prod y x := by
  refine Quotient.inductionOn₂ x y ?_
  intro a b
  exact same (x := a.multiply b) (y := b.multiply a) (Int.mul_comm _ _) (times_comm _ _)

theorem prod_assoc (x y z : Q2) : prod (prod x y) z = prod x (prod y z) := by
  refine Quotient.inductionOn₃ x y z ?_
  intro a b c
  exact same (x := (a.multiply b).multiply c) (y := a.multiply (b.multiply c))
    (Int.mul_assoc _ _ _) (times_assoc _ _ _)

theorem prod_cast (i : Int) (x : Q2) : prod (cast i) x = mul i x := by
  refine Quotient.inductionOn x ?_
  intro a
  exact same (x := (Ratio.whole (int i)).multiply a) (y := a.smul i)
    (Int.one_mul _) (int_times _ _)

theorem distribute (x y z : Q2) : prod x (add y z) = add (prod x y) (prod x z) := by
  refine Quotient.inductionOn₃ x y z ?_
  intro a b c
  change put (a.multiply (b.add c)) = put ((a.multiply b).add (a.multiply c))
  apply eq
  simp only [Ratio.equiv,Ratio.multiply,Ratio.add,Quad.distribute,scaled_right,scale_add,
    scale_scale,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]

noncomputable def model : Numbers where
  V := Q2
  le := le
  refl := reflexive
  trans := transitive
  total := total
  antisymm := antisymmetric
  cast := cast
  cast_le := cast_le
  add := add
  assoc := add_assoc
  comm := add_comm
  zero := add_zero
  cast_add := cast_add
  mul := mul
  mul_zero := mul_zero
  mul_one := mul_one
  mul_add := mul_add
  add_mul := add_mul
  mul_mul := mul_mul
  mul_cast := mul_cast
  scale := scale_le
  translate := translate
  divide := divide
  divisible := divisible
  ceil x := Classical.choose (ceil_exists x)
  ceil_le x := Classical.choose_spec (ceil_exists x)
  prod := prod
  prod_assoc := prod_assoc
  prod_comm := prod_comm
  prod_cast := prod_cast
  distribute := distribute

end InvarGenT.Rational.Q2

namespace InvarGenT.Rational.Q2
open Quad

theorem root : model.prod (inject Quad.root) (inject Quad.root) = model.cast 2 := by
  change put ((Ratio.whole Quad.root).multiply (.whole Quad.root)) = put (.whole (int 2))
  exact same rfl root_square

theorem positive : model.Positive := by
  change ∀ x y : Q2, le (cast 0) x → le (cast 0) y → le (cast 0) (prod x y)
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro a b
  change Ratio.le (.whole (int 0)) a → Ratio.le (.whole (int 0)) b →
    Ratio.le (.whole (int 0)) (a.multiply b)
  simp only [Ratio.le,Ratio.whole,scale_int,Int.mul_zero,scale_one,Ratio.multiply]
  exact Quad.nonnegative

end InvarGenT.Rational.Q2

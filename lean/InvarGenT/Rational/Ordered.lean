import InvarGenT.Rational.Ratio

namespace InvarGenT.Rational
open Quad

abbrev Q2 := Quotient Ratio.setoid

namespace Q2

def put (x : Ratio) : Q2 := Quotient.mk Ratio.setoid x
def inject (x : Quad) := put (.whole x)
def cast (i : Int) := inject (int i)
def le (x y : Q2) : Prop :=
  Quotient.liftOn₂ x y Ratio.le (fun _ _ _ _ h k => Ratio.le_compat h k)

theorem eq {x y : Ratio} (same : x.equiv y) : put x = put y := Quotient.sound same

theorem same {x y : Ratio} (d : x.den = y.den) (n : x.num = y.num) : put x = put y := by
  apply eq
  rw [Ratio.equiv,d,n]

def add (x y : Q2) : Q2 :=
  Quotient.liftOn₂ x y (fun a b => put (a.add b)) (fun _ _ _ _ h k => eq (Ratio.add_compat h k))

def prod (x y : Q2) : Q2 :=
  Quotient.liftOn₂ x y (fun a b => put (a.multiply b))
    (fun _ _ _ _ h k => eq (Ratio.multiply_compat h k))

def mul (i : Int) (x : Q2) : Q2 :=
  Quotient.liftOn x (fun a => put (a.smul i)) (fun _ _ h => eq (Ratio.smul_compat i h))

def divide (i : Int) (x : Q2) : Q2 :=
  Quotient.liftOn x (fun a => put (a.divide i)) (fun _ _ h => eq (Ratio.divide_compat i h))

variable {x y z : Q2}

theorem reflexive (x : Q2) : le x x := Quotient.inductionOn x Ratio.refl

theorem transitive (a : le x y) (b : le y z) : le x z := by
  revert a b
  exact Quotient.inductionOn₃ x y z (fun _ _ _ => Ratio.trans)

theorem total (x y : Q2) : le x y ∨ le y x := by
  refine Quotient.inductionOn₂ x y ?_
  exact fun a b => Quad.total (scale b.den a.num) (scale a.den b.num)

theorem antisymmetric (a : le x y) (b : le y x) : x = y := by
  revert a b
  exact Quotient.inductionOn₂ x y (fun _ _ h k => eq ((Ratio.iff_eq _ _).mpr ⟨h,k⟩))

theorem cast_le (i j : Int) : le (cast i) (cast j) ↔ i ≤ j := by
  change Quad.le (scale 1 (int i)) (scale 1 (int j)) ↔ _
  rw [scale_one,scale_one,int_le]

theorem translate (x y z : Q2) : le (add x z) (add y z) ↔ le x y := by
  refine Quotient.inductionOn₃ x y z ?_
  intro a b c
  change Ratio.le (a.add c) (b.add c) ↔ Ratio.le a b
  let k := c.den*c.den
  let w := scale (a.den*b.den*c.den) c.num
  have h := Quad.translated (scale k (scale b.den a.num)) (scale k (scale a.den b.num)) w
  rw [Quad.scaled (Int.mul_pos c.pos c.pos)] at h
  simpa only [Ratio.le,Ratio.add,w,k,scale_add,scale_scale,Int.mul_assoc,Int.mul_left_comm,
    Int.mul_comm] using h

theorem scale_le {i : Int} (pos : 0 < i) (x y : Q2) : le (mul i x) (mul i y) ↔ le x y := by
  refine Quotient.inductionOn₂ x y ?_
  intro a b
  change Ratio.le (a.smul i) (b.smul i) ↔ Ratio.le a b
  simp only [Ratio.le,Ratio.smul]
  rw [scale_swap b.den i,scale_swap a.den i,Quad.scaled pos]

theorem bounded (x : Q2) : ∃ l u, le (cast l) x ∧ le x (cast u) :=
  Quotient.inductionOn x Ratio.bounded

private theorem least (P : Int → Prop) {l u : Int} (upper : P u)
    (lower : ∀ i, P i → l ≤ i) : ∃ k, P k ∧ ∀ i, P i → k ≤ i := by
  by_cases none : ∀ i, P i → u ≤ i
  · exact ⟨u,upper,none⟩
  · have earlier : ∃ i, P i ∧ i < u := by
      apply Classical.byContradiction
      intro h; exact none (fun i pi => Int.le_of_not_gt (fun lt => h ⟨i,pi,lt⟩))
    obtain ⟨i,pi,lt⟩ := earlier
    have := lower i pi
    exact least P pi lower
termination_by (u-l).toNat
decreasing_by omega

theorem ceil_exists (x : Q2) : ∃ k : Int, ∀ i, le x (cast i) ↔ k ≤ i := by
  obtain ⟨l,u,low,high⟩ := bounded x
  have lower (i : Int) (h : le x (cast i)) := (cast_le _ _).mp (transitive low h)
  obtain ⟨k,ok,first⟩ := least (fun i => le x (cast i)) high lower
  exact ⟨k,fun i => ⟨first i,fun h => transitive ok ((cast_le _ _).mpr h)⟩⟩

end Q2
end InvarGenT.Rational

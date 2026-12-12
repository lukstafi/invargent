import InvarGenT.Rational.Comparison

namespace InvarGenT.Rational.Quad

structure Ratio where
  num : Quad
  den : Int
  pos : 0 < den

namespace Ratio

def le (x y : Ratio) := Quad.le (scale y.den x.num) (scale x.den y.num)
def equiv (x y : Ratio) := scale y.den x.num = scale x.den y.num

theorem refl (x : Ratio) : le x x := Quad.refl _

theorem trans {x y z : Ratio} (p : le x y) (q : le y z) : le x z := by
  have a := (scaled z.pos _ _).mpr p
  have b := (scaled x.pos _ _).mpr q
  rw [scale_swap z.den y.den,scale_swap z.den x.den] at a
  rw [scale_swap x.den y.den] at b
  exact (scaled y.pos _ _).mp (Quad.trans a b)

theorem iff_eq (x y : Ratio) : equiv x y ↔ le x y ∧ le y x := by
  unfold equiv le
  exact ⟨fun h => by rw [h]; exact ⟨Quad.refl _,Quad.refl _⟩,
    fun h => Quad.antisymm h.1 h.2⟩

def setoid : Setoid Ratio where
  r := equiv
  iseqv := ⟨fun _ => rfl,fun h => Eq.symm h,by
    intro x y z a b
    obtain ⟨h,k⟩ := (iff_eq x y).mp a
    obtain ⟨m,n⟩ := (iff_eq y z).mp b
    exact (iff_eq x z).mpr ⟨trans h m,trans n k⟩⟩

theorem le_compat {x x' y y' : Ratio} (hx : equiv x x') (hy : equiv y y') :
    le x y = le x' y' := by
  obtain ⟨a,b⟩ := (iff_eq _ _).mp hx
  obtain ⟨c,d⟩ := (iff_eq _ _).mp hy
  exact propext ⟨fun h => trans b (trans h c),fun h => trans a (trans h d)⟩

def whole (v : Quad) : Ratio := ⟨v,1,by decide⟩

def add (x y : Ratio) : Ratio :=
  ⟨plus (scale y.den x.num) (scale x.den y.num),x.den*y.den,Int.mul_pos x.pos y.pos⟩

def multiply (x y : Ratio) : Ratio := ⟨times x.num y.num,x.den*y.den,Int.mul_pos x.pos y.pos⟩
def smul (i : Int) (x : Ratio) : Ratio := ⟨scale i x.num,x.den,x.pos⟩
def divide (i : Int) (x : Ratio) : Ratio :=
  if h : 0 < i then ⟨x.num,i*x.den,Int.mul_pos h x.pos⟩ else whole (int 0)

theorem add_compat {x x' y y' : Ratio} (hx : equiv x x') (hy : equiv y y') :
    equiv (add x y) (add x' y') := by
  simp only [equiv,add,scale_add]
  congr 1
  · simpa only [scale_scale,Int.mul_left_comm,Int.mul_assoc,Int.mul_comm]
      using congrArg (scale (y.den*y'.den)) hx
  · simpa only [scale_scale,Int.mul_left_comm,Int.mul_assoc,Int.mul_comm]
      using congrArg (scale (x.den*x'.den)) hy

theorem multiply_compat {x x' y y' : Ratio} (hx : equiv x x') (hy : equiv y y') :
    equiv (multiply x y) (multiply x' y') := by
  unfold equiv at hx hy
  simp only [equiv,multiply]
  have expand (i j : Int) (a b : Quad) :
      scale (i*j) (times a b) = times (scale i a) (scale j b) := by
    rw [scaled_left,scaled_right,scale_scale]
  rw [expand,expand,hx,hy]

theorem smul_compat (i : Int) {x y : Ratio} (eq : equiv x y) :
    equiv (smul i x) (smul i y) := by
  unfold equiv at eq
  simp only [equiv,smul]
  rw [scale_swap y.den i,scale_swap x.den i,eq]

theorem divide_compat (i : Int) {x y : Ratio} (eq : equiv x y) :
    equiv (divide i x) (divide i y) := by
  unfold divide
  split
  · simpa only [equiv,scale_scale] using congrArg (scale i) eq
  · exact rfl

theorem bounded (x : Ratio) :
    ∃ l u : Int, le (whole (int l)) x ∧ le x (whole (int u)) := by
  obtain ⟨l,u,low,high⟩ := Quad.bounded x.num
  refine ⟨min l 0,max u 0,?_,?_⟩
  · simp only [le,whole,scale_one,scale_int]
    refine Quad.trans ((int_le _ _).mpr ?_) low
    have := Int.mul_le_mul_of_nonpos_right (show 1 ≤ x.den from x.pos)
      (show min l 0 ≤ (0 : Int) by omega)
    omega
  · simp only [le,whole,scale_one,scale_int]
    refine Quad.trans high ((int_le _ _).mpr ?_)
    have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ x.den from x.pos)
      (show 0 ≤ max u (0 : Int) by omega)
    omega

end Ratio
end InvarGenT.Rational.Quad

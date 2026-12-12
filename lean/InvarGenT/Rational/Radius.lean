import InvarGenT.Rational.Axis

namespace InvarGenT.Rational.Axis
variable {A : Axis}

def Pos (A : Axis) (ε : A.V) := ¬ A.le ε (A.cast 0)

def sub (A : Axis) (x y : A.V) := A.add x (A.neg y)

/-- Closed error interval. -/
def Near (A : Axis) (ε x y : A.V) := A.le (A.sub x y) ε ∧ A.le (A.sub y x) ε

variable (A)

theorem sub_le (x y z : A.V) : A.le (A.sub x y) z ↔ A.le x (A.add z y) := by
  rw [sub,A.shift,A.neg_neg]

theorem sub_zero (x y : A.V) : A.le (A.sub x y) (A.cast 0) ↔ A.le x y := by
  rw [A.sub_le,A.zero_left]

theorem sub_pos {x y : A.V} (h : ¬ A.le x y) : A.Pos (A.sub x y) :=
  fun no => h ((A.sub_zero _ _).mp no)

theorem opposite (x y : A.V) : A.neg (A.sub x y) = A.sub y x := by
  have distribute (a b : A.V) : A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := A.mul_add _ _ _
  rw [sub,distribute,A.neg_neg,A.comm,sub]

theorem chain (x y z : A.V) :
    A.add (A.sub x y) (A.sub y z) = A.sub x z := by
  simp only [sub]
  rw [A.assoc,← A.assoc (A.neg y),A.comm (A.neg y),A.add_neg,A.zero_left]

theorem plus_sub (x y u v : A.V) :
    A.sub (A.add x u) (A.add y v) = A.add (A.sub x y) (A.sub u v) := by
  simp only [sub,neg,A.mul_add]
  rw [A.exchange]

theorem add_le {x y z w : A.V} (a : A.le x y) (b : A.le z w) :
    A.le (A.add x z) (A.add y w) := by
  apply A.trans ((A.translate _ _ z).mpr a)
  rw [A.comm y z,A.comm y w]
  exact (A.translate _ _ y).mpr b

theorem pos_divide {ε : A.V} (pos : A.Pos ε) {d : Int} (hd : 0 < d) :
    A.Pos (A.divide d ε) := by
  intro no
  have bad := (A.scale hd _ _).mpr no
  rw [A.divisible hd,A.mul_cast,Int.mul_zero] at bad
  exact pos bad

theorem minimum {x y : A.V} (a : A.Pos x) (b : A.Pos y) :
    ∃ z, A.Pos z ∧ A.le z x ∧ A.le z y := by
  rcases A.total x y with h|h
  · exact ⟨x,a,A.refl _,h⟩
  · exact ⟨y,b,h,A.refl _⟩

theorem one_pos : A.Pos (A.cast 1) := by
  unfold Pos; rw [A.cast_le]; decide

theorem twice (x : A.V) : A.add x x = A.mul 2 x := by
  simpa [A.mul_one] using (A.add_mul 1 1 x).symm

variable {A} {x y z u v ε δ : A.V}

theorem Near.weaken (h : A.Near ε x y) (le : A.le ε δ) : A.Near δ x y :=
  ⟨A.trans h.1 le,A.trans h.2 le⟩

theorem Near.symm (h : A.Near ε x y) : A.Near ε y x := ⟨h.2,h.1⟩

theorem Near.trans (h : A.Near ε x y) (k : A.Near δ y z) : A.Near (A.add ε δ) x z :=
  ⟨by rw [← A.chain x y z]; exact A.add_le h.1 k.1,
    by rw [← A.chain z y x,A.comm ε δ]; exact A.add_le k.2 h.2⟩

theorem Near.plus (h : A.Near ε x y) (k : A.Near δ u v) :
    A.Near (A.add ε δ) (A.add x u) (A.add y v) :=
  ⟨by rw [A.plus_sub]; exact A.add_le h.1 k.1,
    by rw [A.plus_sub]; exact A.add_le h.2 k.2⟩

theorem near_self (p : A.Pos ε) (x : A.V) : A.Near ε x x := by
  have z := A.strict_of_not p
  rw [Near,sub,A.add_neg]
  exact ⟨z,z⟩

theorem strict_stable (no : ¬ A.le x y) :
    ∃ r, A.Pos r ∧ ∀ u v, A.Near r x u → A.Near r y v → ¬ A.le u v := by
  let r := A.divide 3 (A.sub x y)
  have pos : A.Pos r := A.pos_divide (A.sub_pos no) (by decide)
  refine ⟨r,pos,?_⟩
  intro u v left right bad
  have mid : A.le (A.sub x v) r := (A.sub_le _ _ _).mpr
    (A.trans ((A.sub_le _ _ _).mp left.1) (A.add_le (A.refl _) bad))
  have bound := A.add_le mid right.2
  rw [A.chain,A.twice] at bound
  have eq : A.sub x y = A.add r (A.mul 2 r) := by
    have step := A.add_mul 1 2 r
    rw [show (1 : Int) + 2 = 3 by decide,A.mul_one,A.divisible (by decide)] at step
    exact step
  apply pos
  rw [← A.translate _ _ (A.mul 2 r),A.zero_left,← eq]
  exact bound

end InvarGenT.Rational.Axis

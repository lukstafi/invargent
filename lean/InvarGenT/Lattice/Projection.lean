import InvarGenT.Lattice.Principal

namespace InvarGenT.Lattice.Model
variable {p : Order} {a : Model p}

structure Projection (a : Model p) (xs : List a.d.V) where
  extra : a.d.Cut
  decided : ∀ x ∈ xs, extra.Decides x
  fixed : Fin p.k → a.d.Cut
  each : ∀ i, ∀ x ∈ xs, (fixed i).Decides x
  principal : ∀ i, ∀ j < p.k, (fixed i).point (a.g j) = p.le i j

namespace Projection
variable {xs : List a.d.V} (s : Projection a xs)

noncomputable def mkFrom (neg : a.Negative) (c : a.d.Cut) (h : ∀ x ∈ xs, c.Decides x) :
    Projection a xs where
  extra := c
  decided := h
  fixed i := (a.principal neg i xs).choose
  each i := (a.principal neg i xs).choose_spec.1
  principal i := (a.principal neg i xs).choose_spec.2

noncomputable def proj (x : a.d.V) : BitVec (p.k+1) :=
  BitVec.cons (s.extra.point x) (bits p.k fun i =>
    if h : i < p.k then (s.fixed ⟨i,h⟩).point x else false)

@[simp] theorem first (x : a.d.V) : (s.proj x).getMsbD 0 = s.extra.point x := by
  simp [proj]

@[simp] theorem later (x : a.d.V) (i : Nat) (h : i < p.k) :
    (s.proj x).getMsbD (i+1) = (s.fixed ⟨i,h⟩).point x := by
  simp [proj,h]

theorem mono {x y : a.d.V} (h : a.d.le x y) : subset (s.proj x) (s.proj y) := by
  apply subset_iff.mpr
  intro i hi
  cases i with
  | zero => simp only [first]; exact s.extra.mono h
  | succ i =>
    simp only [later _ _ _ (Nat.lt_of_succ_lt_succ hi)]
    exact (s.fixed _).mono h

theorem separates {x y : a.d.V} (yes : s.extra.point x) (no : ¬s.extra.point y) :
    ¬subset (s.proj x) (s.proj y) := by
  intro h
  apply no
  have ht := subset_iff.mp h 0 (Nat.zero_lt_succ _)
  simp only [first] at ht
  exact ht yes

@[simp] theorem declared (i : Fin p.k) :
    s.proj (a.g i) = p.constant (a.world s.extra) i := by
  apply BitVec.eq_of_getMsbD_eq
  intro j hj
  cases j with
  | zero => simp [world,i.isLt]
  | succ j =>
    have h := Nat.lt_of_succ_lt_succ hj
    rw [later _ _ _ h,p.fixed_bit _ _ _ h,s.principal _ i i.isLt]

@[simp] theorem bot : s.proj a.d.bot = 0 := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  cases i with
  | zero => simp
  | succ i => simp [Nat.lt_of_succ_lt_succ hi]

@[simp] theorem top : s.proj a.d.top = BitVec.allOnes _ := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  cases i with
  | zero => simp
  | succ i => simp [hi,Nat.lt_of_succ_lt_succ hi]

theorem meet (x y : a.d.V) : s.proj (a.d.meet x y) = s.proj x &&& s.proj y := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  cases i with
  | zero => simp [DL.Cut.meet]
  | succ i => simp [Nat.lt_of_succ_lt_succ hi,DL.Cut.meet]

theorem join {x y : a.d.V} (mx : x ∈ xs) (my : y ∈ xs) :
    s.proj (a.d.join x y) = s.proj x ||| s.proj y := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  cases i with
  | zero => simp only [first,BitVec.getMsbD_or]; exact s.extra.join (s.decided _ mx) (s.decided _ my)
  | succ i =>
    simp only [later _ _ _ (Nat.lt_of_succ_lt_succ hi),BitVec.getMsbD_or]
    exact (s.fixed _).join (s.each _ _ mx) (s.each _ _ my)

end Projection
end InvarGenT.Lattice.Model

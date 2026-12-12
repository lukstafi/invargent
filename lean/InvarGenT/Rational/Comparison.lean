import InvarGenT.Rational.Quadratic

namespace InvarGenT.Rational.Quad

def Below (x y : Quad) := x.a ≤ y.a ∧ x.b ≤ y.b
def le (x y : Quad) := ∃ n, Below (turn n x) (turn n y)
variable {x y z : Quad}

theorem Below.step_le (h : Below x y) : Below x.step y.step := by
  simp only [Below,step] at *
  omega

theorem Below.later (h : Below x y) (m : Nat) : Below (turn m x) (turn m y) := by
  induction m with
  | zero => exact h
  | succ _ ih => exact ih.step_le

theorem parallel (p : le x y) {u v : Quad} (q : le u v) :
    ∃ n, Below (turn n x) (turn n y) ∧ Below (turn n u) (turn n v) := by
  obtain ⟨n,p⟩ := p
  obtain ⟨m,q⟩ := q
  exact ⟨m+n,by rw [turn_add,turn_add]; exact p.later _,
    by rw [Nat.add_comm,turn_add,turn_add]; exact q.later _⟩

theorem refl (x : Quad) : le x x := ⟨0,Int.le_refl _,Int.le_refl _⟩

theorem trans (a : le x y) (b : le y z) : le x z := by
  obtain ⟨n,p,q⟩ := parallel a b
  exact ⟨n,Int.le_trans p.1 q.1,Int.le_trans p.2 q.2⟩

theorem antisymm (a : le x y) (b : le y x) : x = y := by
  obtain ⟨_,p,q⟩ := parallel a b
  exact turn_cancel (ext (Int.le_antisymm p.1 q.1) (Int.le_antisymm p.2 q.2))

theorem earlier (h : le x.step y.step) : le x y := by
  obtain ⟨n,p⟩ := h
  exact ⟨n+1,by rw [turn_add,turn_add]; exact p⟩

/-- While the two differences disagree in sign, either the next
    rotation settles it or the sum of absolute differences falls. -/
theorem total (x y : Quad) : le x y ∨ le y x := by
  by_cases l : Below x y
  · exact .inl ⟨0,l⟩
  by_cases r : Below y x
  · exact .inr ⟨0,r⟩
  by_cases l' : Below x.step y.step
  · exact .inl ⟨1,l'⟩
  by_cases r' : Below y.step x.step
  · exact .inr ⟨1,r'⟩
  exact (total x.step y.step).imp earlier earlier
termination_by (x.a-y.a).natAbs + (x.b-y.b).natAbs
decreasing_by
  simp only [Below,step] at *
  omega

theorem translated (x y z : Quad) : le (plus x z) (plus y z) ↔ le x y := by
  unfold le
  apply exists_congr
  intro n
  rw [turn_plus,turn_plus]
  simp only [Below,plus]
  omega

theorem scaled {i : Int} (pos : 0 < i) (x y : Quad) : le (scale i x) (scale i y) ↔ le x y := by
  unfold le
  apply exists_congr
  intro n
  rw [turn_scale,turn_scale]
  exact ⟨fun h => ⟨Int.le_of_mul_le_mul_left h.1 pos,Int.le_of_mul_le_mul_left h.2 pos⟩,
    fun h => ⟨Int.mul_le_mul_of_nonneg_left h.1 (Int.le_of_lt pos),
      Int.mul_le_mul_of_nonneg_left h.2 (Int.le_of_lt pos)⟩⟩

theorem int_le (i j : Int) : le (int i) (int j) ↔ i ≤ j := by
  have lift {a b : Int} (h : a ≤ b) : le (int a) (int b) := ⟨0,h,Int.le_refl _⟩
  refine ⟨fun h => ?_,lift⟩
  rcases Int.le_total i j with ok|back
  · exact ok
  · have eq : i = j := congrArg a (antisymm h (lift back))
    omega

theorem bounded (x : Quad) : ∃ l u : Int, le (int l) x ∧ le x (int u) := by
  refine ⟨min x.step.a x.step.b,max x.step.a x.step.b,⟨1,?_⟩,⟨1,?_⟩⟩ <;>
    simp [Below,turn,int,step] <;> omega

theorem turn_zero (n : Nat) : turn n (int 0) = int 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [turn,ih]; rfl

theorem nonnegative (hx : le (int 0) x) (hy : le (int 0) y) : le (int 0) (times x y) := by
  obtain ⟨m,p⟩ := hx
  obtain ⟨n,q⟩ := hy
  rw [turn_zero] at p q
  refine ⟨m+n,?_⟩
  rw [turn_zero,turn_add,times_comm,turn_times,times_comm,turn_times]
  exact ⟨Int.add_nonneg (Int.mul_nonneg p.1 q.1)
    (Int.mul_nonneg (by decide) (Int.mul_nonneg p.2 q.2)),
    Int.add_nonneg (Int.mul_nonneg p.1 q.2) (Int.mul_nonneg p.2 q.1)⟩

end InvarGenT.Rational.Quad

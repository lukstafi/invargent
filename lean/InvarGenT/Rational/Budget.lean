import InvarGenT.Rational.Free

namespace InvarGenT.Rational.Linear

/-- A finite set of numeric parameters may grow when a type variable
    is opened. The test budget is independent of the parameter count. -/
def cost : Linear → Nat
  | .zero | .var _ => 1
  | .plus s t => s.cost + t.cost + 1
  | .scale k t => (k.natAbs+1) * (t.cost+1)

theorem scale_cost (k : Int) (s : Linear) :
    (scale k s).cost = k.natAbs * s.cost + k.natAbs + s.cost + 1 := by
  simp [cost,Nat.add_mul,Nat.mul_add,Nat.add_assoc]; omega

theorem coeff_cost (t : Linear) : t.coeff.natAbs ≤ t.cost := by
  induction t with
  | zero => decide
  | var i => cases i <;> simp [coeff,cost]
  | plus s t ih jh =>
    simp only [coeff,cost]
    have := Int.natAbs_add_le s.coeff t.coeff
    omega
  | scale k t ih =>
    rw [scale_cost,coeff,Int.natAbs_mul]
    have := Nat.mul_le_mul_left k.natAbs ih
    omega

theorem tail_cost (t : Linear) : t.tail.cost ≤ t.cost := by
  induction t with
  | zero => exact Nat.le_refl _
  | var i => cases i <;> exact Nat.le_refl _
  | plus s t ih jh => simp only [tail,cost]; omega
  | scale k t ih => exact Nat.mul_le_mul_left _ (Nat.succ_le_succ ih)

theorem rest_cost (t : Linear) : t.rest.cost ≤ 2*(t.cost+1) := by
  have := t.tail_cost
  unfold rest; split
  · omega
  · rw [cost]; simp; omega

def grow (n : Nat) := 2*((n+2)*(2*(n+1)+1))+1

theorem le_grow (n : Nat) : n ≤ grow n := by
  unfold grow
  have := Nat.mul_le_mul_left (n+2) (show 1 ≤ 2*(n+1)+1 by omega)
  omega

theorem projected_cost {n : Nat} {ts : List Linear} (h : ∀ t ∈ ts, t.cost ≤ n) :
    ∀ t ∈ projected ts, t.cost ≤ grow n := by
  intro t m
  rcases List.mem_append.mp m with tails | crossings
  · obtain ⟨s,ms,rfl⟩ := List.mem_map.mp tails
    exact Nat.le_trans s.tail_cost (Nat.le_trans (h _ ms) (le_grow n))
  · obtain ⟨s,ms,r⟩ := List.mem_flatMap.mp crossings
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp r
    have den (v : Linear) (m : v ∈ ts) : v.denominator.natAbs + 1 ≤ n + 2 := by
      have := h v m
      have := v.coeff_cost
      unfold denominator; split <;> omega
    have rest (v : Linear) (m : v ∈ ts) : v.rest.cost+1 ≤ 2*(n+1)+1 := by
      have := h v m
      have := v.rest_cost
      omega
    have := Nat.mul_le_mul (den _ mu) (rest _ ms)
    have := Nat.mul_le_mul (den _ ms) (rest _ mu)
    simp only [crossing,cost,Int.natAbs_neg,grow]
    omega

def rename (f : Nat → Nat) : Linear → Linear
  | .zero => .zero
  | .var i => .var (f i)
  | .plus s t => .plus (s.rename f) (t.rename f)
  | .scale k t => .scale k (t.rename f)

theorem rename_cost (t : Linear) (f : Nat → Nat) : (t.rename f).cost = t.cost := by
  induction t <;> simp_all [rename,cost]

theorem rename_width {n : Nat} {f : Nat → Nat} (t : Linear) (small : ∀ i, f i < n) :
    (t.rename f).width ≤ n := by
  induction t with
  | var i => exact small i
  | _ => simp_all [width,rename,Nat.max_le]

theorem rename_eval (t : Linear) (A : Axis) (ρ : Nat → A.V) (f : Nat → Nat) :
    (t.rename f).eval A ρ = t.eval A (ρ ∘ f) := by
  induction t <;> simp_all [eval,rename,Function.comp]

end InvarGenT.Rational.Linear

namespace InvarGenT.Rational.Linear

def build (width : Nat) : Nat → List Linear
  | 0 => []
  | b+1 =>
    let ts := build width b
    (.zero :: (List.range width).map var) ++
    ts.flatMap fun s =>
      (ts.map (plus s)) ++
      ((List.range (b+1)).flatMap fun (k : Nat) => [scale k s,scale (-(k:Int)) s])

theorem build_complete {n b : Nat} {t : Linear} (w : t.width ≤ n) (c : t.cost ≤ b) :
    t ∈ build n b := by
  induction t generalizing b with
  | zero =>
    cases b
    · contradiction
    · exact List.mem_append_left _ (.head _)
  | var i =>
    cases b
    · contradiction
    · exact List.mem_append_left _ (.tail _ (List.mem_map.mpr ⟨i,List.mem_range.mpr w,rfl⟩))
  | plus s t ih jh =>
    simp only [width,Nat.max_le] at w
    rw [cost] at c
    cases b
    · omega
    · apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨s,ih w.1 (by omega),
        List.mem_append_left _ (List.mem_map.mpr ⟨t,jh w.2 (by omega),rfl⟩)⟩
  | scale k s ih =>
    rw [scale_cost] at c
    cases b
    · omega
    · apply List.mem_append_right
      refine List.mem_flatMap.mpr ⟨s,ih w (by omega),List.mem_append_right _
        (List.mem_flatMap.mpr ⟨k.natAbs,List.mem_range.mpr (by omega),?_⟩)⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false,scale.injEq,and_true]
      omega

def suite (n b : Nat) := (build n b).filter (fun t => t.cost ≤ b)

theorem suite_mem {n b : Nat} {t : Linear} (w : t.width ≤ n) (c : t.cost ≤ b) :
    t ∈ suite n b := List.mem_filter.mpr ⟨build_complete w c,decide_eq_true c⟩

theorem suite_cost (n b : Nat) : ∀ t ∈ suite n b, t.cost ≤ b :=
  fun _ m => of_decide_eq_true (List.mem_filter.mp m).2

end InvarGenT.Rational.Linear

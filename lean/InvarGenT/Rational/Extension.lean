import InvarGenT.Rational.Cuts
import InvarGenT.Rational.Linear

namespace InvarGenT.Rational.Linear
variable {A B : Axis} {ρ : Nat → A.V} {τ : Nat → B.V} {ts : List Linear}

private def stops (ts : List Linear) (c : Linear → Int) :=
  ts.flatMap fun s => [(s,c s),(s,c s - 1)]

private theorem mem_stops (ts : List Linear) (c : Linear → Int) (s : Linear) (i : Int) :
    (s,i) ∈ stops ts c ↔ s ∈ ts ∧ (i = c s ∨ i = c s - 1) := by
  simp [stops,eq_comm,← and_or_left]
  exact ⟨fun ⟨_,m,rfl,h⟩ => ⟨m,h⟩,fun ⟨m,h⟩ => ⟨_,m,rfl,h⟩⟩

private theorem threshold {x y : Int} (same : ∀ i, i = x ∨ i = x-1 → (x ≤ i ↔ y ≤ i)) :
    ∀ i, x ≤ i ↔ y ≤ i := by
  have := same x (.inl rfl)
  have := same (x-1) (.inr rfl)
  omega

/-- Projecting a list of forms suffices to match *every* choice of a new
    value. At each form, two neighboring integer tests fix its ceiling.
    Their endpoints induce a finite cut in the second model. -/
theorem Agree.extend (h : Agree A B ρ τ (projected ts)) (x : A.V) :
    ∃ y, Agree A B (push x ρ) (push y τ) ts := by
  let c := fun s : Linear => A.ceil (s.eval A (push x ρ))
  let f := fun i : Linear × Int => i.1.endpoint A ρ i.2
  let g := fun i : Linear × Int => i.1.endpoint B τ i.2
  have same : ∀ i ∈ stops ts c, ∀ j ∈ stops ts c, A.le (f i) (f j) ↔ B.le (g i) (g j) := by
    rintro ⟨s,u⟩ m ⟨t,v⟩ n
    obtain ⟨ms,_⟩ := (mem_stops ..).mp m
    obtain ⟨mt,_⟩ := (mem_stops ..).mp n
    simpa only [f,g,compare_endpoints] using
      h _ (crossing_projected ms mt) (s.denominator * t.offset v - t.denominator * s.offset u)
  obtain ⟨y,cut⟩ := match_cut _ f g same x
  refine ⟨y,?_⟩
  intro s ms
  simp only [A.ceil_le,B.ceil_le]
  apply threshold
  intro i one
  rw [← A.ceil_le,← B.ceil_le]
  specialize cut (s,i) ((mem_stops ..).mpr ⟨ms,one⟩)
  rcases Int.lt_trichotomy s.coeff 0 with neg | zero | pos
  · rw [negative_test neg,negative_test neg]
    exact cut.2
  · rw [s.separate,s.separate,zero,A.mul_zero,B.mul_zero,A.zero_left,B.zero_left]
    exact h _ (tail_projected ms) _
  · rw [positive_test pos,positive_test pos]
    exact cut.1

/-- The same observation invariant handles an integer binder without
    choosing an approximation. Both models use the very same integer. -/
theorem Agree.integer (h : Agree A B ρ τ (ts.map tail)) (k : Int) :
    Agree A B (push (A.cast k) ρ) (push (B.cast k) τ) ts := by
  intro s ms i
  rw [s.separate,s.separate,A.mul_cast,B.mul_cast,A.comm,B.comm,A.shift,B.shift,
    A.neg_cast,B.neg_cast,A.cast_add,B.cast_add]
  exact h _ (List.mem_map.mpr ⟨s,ms,rfl⟩) _

end InvarGenT.Rational.Linear

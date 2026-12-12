import InvarGenT.Rational.Transfer

namespace InvarGenT.Rational
namespace Linear
variable {A B : Axis} {ts : List Linear}

def width : Linear → Nat
  | .zero => 0
  | .var n => n+1
  | .plus s t => max s.width t.width
  | .scale _ s => s.width

theorem tail_width (s : Linear) : s.tail.width = s.width - 1 := by
  induction s with
  | var i => cases i <;> simp [tail,width]
  | plus => simp [tail,width, *]; omega
  | _ => simp_all [tail,width]

theorem rest_width (s : Linear) : s.rest.width = s.width - 1 := by
  unfold rest; split <;> simp [width,tail_width]

theorem shrinks {n : Nat} (h : ∀ t ∈ ts, t.width ≤ n+1) :
    ∀ t ∈ projected ts, t.width ≤ n := by
  intro t m
  rcases List.mem_append.mp m with tail | pairs
  · obtain ⟨s,ms,rfl⟩ := List.mem_map.mp tail
    rw [tail_width]
    have := h s ms; omega
  · obtain ⟨s,ms,hit⟩ := List.mem_flatMap.mp pairs
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp hit
    simp only [crossing,width,rest_width]
    have := h s ms
    have := h u mu
    omega

private theorem no_inputs (A : Axis) (ρ : Nat → A.V) {t : Linear} (h : t.width ≤ 0) :
    t.eval A ρ = A.cast 0 := by
  induction t with
  | zero => rfl
  | var => simp [width] at h
  | plus s u ih jh =>
    simp only [width,Nat.max_le] at h
    rw [eval,ih h.1,jh h.2,A.zero]
  | scale k s ih => simp [eval,ih h,A.mul_cast]

private theorem bounded (ts : List Linear) : ∃ n, ∀ t ∈ ts, t.width ≤ n := by
  induction ts with
  | nil => exact ⟨0,by simp⟩
  | cons s ts ih =>
    obtain ⟨n,b⟩ := ih
    refine ⟨max n s.width,?_⟩
    intro t mt
    rcases List.mem_cons.mp mt with rfl | m
    · exact Nat.le_max_right _ _
    · exact Nat.le_trans (b _ m) (Nat.le_max_left _ _)

/-- Only finitely many free coordinates need to be matched. The proof
    matches the oldest one first, after projecting all younger ones. -/
theorem realize (A B : Axis) (ts : List Linear) (ρ : Nat → A.V) :
    ∃ τ, Agree A B ρ τ ts := by
  obtain ⟨n,b⟩ := bounded ts
  induction n generalizing ts ρ with
  | zero =>
    refine ⟨fun _ => B.cast 0,?_⟩
    intro t m i
    rw [no_inputs A _ (b _ m),no_inputs B _ (b _ m),A.cast_le,B.cast_le]
  | succ n ih =>
    obtain ⟨τ,matched⟩ := ih (projected ts) (fun i => ρ (i+1)) (shrinks b)
    obtain ⟨y,step⟩ := matched.extend (ρ 0)
    have rebuild : push (ρ 0) (fun i => ρ (i+1)) = ρ := by funext i; cases i <;> rfl
    rw [rebuild] at step
    exact ⟨_,step⟩

end Linear

namespace Formula
variable {Γ : Type}

def Sat (A : Axis) (p : Formula Γ) := ∃ σ ρ, p.holds A ρ σ
def Valid (A : Axis) (p : Formula Γ) := ∀ σ ρ, p.holds A ρ σ

theorem sat_iff (A B : Axis) (p : Formula Γ) : p.Sat A ↔ p.Sat B := by
  constructor
  · rintro ⟨σ,ρ,h⟩
    obtain ⟨τ,m⟩ := Linear.realize A B p.observations ρ
    exact ⟨σ,τ,(p.transfer σ m).mp h⟩
  · rintro ⟨σ,τ,h⟩
    obtain ⟨ρ,m⟩ := Linear.realize B A p.observations τ
    exact ⟨σ,ρ,(p.transfer σ m).mp h⟩

theorem valid_iff (A B : Axis) (p : Formula Γ) : p.Valid A ↔ p.Valid B := by
  constructor
  · intro h σ τ
    obtain ⟨ρ,m⟩ := Linear.realize B A p.observations τ
    exact (p.transfer σ m).mpr (h σ ρ)
  · intro h σ ρ
    obtain ⟨τ,m⟩ := Linear.realize A B p.observations ρ
    exact (p.transfer σ m).mpr (h σ τ)

end Formula
end InvarGenT.Rational

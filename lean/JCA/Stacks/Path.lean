import JCA.Stacks.Machine

namespace JCA.Stacks

/-- Exactly n edges of a relation. -/
inductive Path {X : Type} (R : X → X → Prop) : Nat → X → X → Prop
  | refl (x) : Path R 0 x x
  | cons {x y z n} : R x y → Path R n y z → Path R (n+1) x z

namespace Path
variable {X Y Q A : Type} {R : X → X → Prop} {T : Y → Y → Prop} {n m : Nat} {x y z : X}

theorem trans (p : Path R n x y) (q : Path R m y z) : Path R (n+m) x z := by
  induction p with
  | refl => simpa using q
  | cons s _ ih => rw [Nat.succ_add]; exact .cons s (ih q)

theorem map (f : X → Y) (step : ∀ {x y}, R x y → T (f x) (f y)) (p : Path R n x y) :
    Path T n (f x) (f y) := by
  induction p with
  | refl => exact .refl _
  | cons s _ ih => exact .cons (step s) ih

theorem mono {R' : X → X → Prop} (step : ∀ {x y}, R x y → R' x y) (p : Path R n x y) :
    Path R' n x y :=
  map id step p

theorem stack_run {M : List (Edge Q A)} {x y} (p : Path (Step M) n x y) : Run M x y := by
  induction p with
  | refl => exact .refl _
  | cons s _ ih => exact .cons s ih

theorem counter_run {M : List (Counter.Edge Q)} {x y} (p : Path (Counter.Step M) n x y) :
    Counter.Run M x y := by
  induction p with
  | refl => exact .refl _
  | cons s _ ih => exact .cons s ih

end Path

theorem Run.count {Q A : Type} {M : List (Edge Q A)} {x y} (r : Run M x y) :
    ∃ n, Path (Step M) n x y := by
  induction r with
  | refl => exact ⟨0,.refl _⟩
  | cons s _ ih =>
    obtain ⟨n,p⟩ := ih
    exact ⟨n+1,.cons s p⟩

theorem counter_count {Q : Type} {M : List (Counter.Edge Q)} {x y} (r : Counter.Run M x y) :
    ∃ n, Path (Counter.Step M) n x y := by
  induction r with
  | refl => exact ⟨0,.refl _⟩
  | cons s _ ih =>
    obtain ⟨n,p⟩ := ih
    exact ⟨n+1,.cons s p⟩

end JCA.Stacks

import InvarGenT.Rational.Extension
import InvarGenT.Rational.Subsort

namespace InvarGenT.Rational

/-- Numeric variables range over the chosen axis. A shared context Γ
    carries all other sorts, in particular the unchanged Int sort.
    Integer terms may be arbitrary functions of Γ. -/
inductive Formula : Type → Type 1 where
  | cmp {Γ : Type} (t : Linear) (c : Γ → Int) : Formula Γ
  | test {Γ : Type} (p : Γ → Prop) : Formula Γ
  | neg {Γ : Type} (p : Formula Γ) : Formula Γ
  | both {Γ : Type} (p q : Formula Γ) : Formula Γ
  | someNum {Γ : Type} (p : Formula Γ) : Formula Γ
  | someShared {Γ I : Type} (p : Formula (Γ × I)) : Formula Γ

namespace Formula
variable {Γ I : Type} {A B : Axis}

def holds (A : Axis) (ρ : Nat → A.V) : {Γ : Type} → Formula Γ → Γ → Prop
  | _, .cmp t c, σ => A.le (t.eval A ρ) (A.cast (c σ))
  | _, .test p, σ => p σ
  | _, .neg p, σ => ¬ p.holds A ρ σ
  | _, .both p q, σ => p.holds A ρ σ ∧ q.holds A ρ σ
  | _, .someNum p, σ => ∃ x : A.V, p.holds A (push x ρ) σ
  | _, .someShared p, σ => ∃ i, p.holds A ρ (σ,i)

def either (p q : Formula Γ) : Formula Γ := .neg (.both (.neg p) (.neg q))
def imp (p q : Formula Γ) : Formula Γ := .neg (.both p (.neg q))
def allNum (p : Formula Γ) : Formula Γ := .neg (.someNum (.neg p))
def allShared (p : Formula (Γ × I)) : Formula Γ := .neg (.someShared (.neg p))

@[simp] theorem holds_either (p q : Formula Γ) (ρ : Nat → A.V) (σ : Γ) :
    (p.either q).holds A ρ σ ↔ p.holds A ρ σ ∨ q.holds A ρ σ := by
  classical
  simp [either,holds,Classical.or_iff_not_imp_left]

@[simp] theorem holds_imp (p q : Formula Γ) (ρ : Nat → A.V) (σ : Γ) :
    (p.imp q).holds A ρ σ ↔ (p.holds A ρ σ → q.holds A ρ σ) := by simp [imp,holds]

@[simp] theorem holds_allNum (p : Formula Γ) (ρ : Nat → A.V) (σ : Γ) :
    p.allNum.holds A ρ σ ↔ ∀ x, p.holds A (push x ρ) σ := by simp [allNum,holds]

@[simp] theorem holds_allShared (p : Formula (Γ × I)) (ρ : Nat → A.V) (σ : Γ) :
    p.allShared.holds A ρ σ ↔ ∀ i, p.holds A ρ (σ,i) := by simp [allShared,holds]

def observations : {Γ : Type} → Formula Γ → List Linear
  | _, .cmp t _ => [t]
  | _, .test _ => []
  | _, .neg p => p.observations
  | _, .both p q => p.observations ++ q.observations
  | _, .someNum p => Linear.projected p.observations
  | _, .someShared p => p.observations

/-- Quantifier alternation is unrestricted. An integer binder may sit
    on either side of a rational binder and vice versa. -/
theorem transfer (p : Formula Γ) (σ : Γ) {ρ : Nat → A.V} {τ : Nat → B.V}
    (match_ : Linear.Agree A B ρ τ p.observations) :
    p.holds A ρ σ ↔ p.holds B τ σ := by
  induction p generalizing ρ τ with
  | cmp t c => exact match_ t (.head _) (c σ)
  | test => rfl
  | neg p ih => exact not_congr (ih σ match_)
  | both p q ih jh =>
    exact and_congr (ih σ (match_.mono (fun _ m => List.mem_append_left _ m)))
      (jh σ (match_.mono (fun _ m => List.mem_append_right _ m)))
  | someNum p ih =>
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨y,matched⟩ := Linear.Agree.extend (ts := p.observations) match_ x
      exact ⟨y,(ih σ matched).mp hx⟩
    · rintro ⟨y,hy⟩
      obtain ⟨x,matched⟩ := Linear.Agree.extend (ts := p.observations) match_.symm y
      exact ⟨x,(ih σ matched.symm).mpr hy⟩
  | someShared p ih => exact exists_congr fun i => ih (σ,i) match_

theorem eval_embed (A : Axis) (t : Linear) (ρ : Nat → A.Q.V) :
    t.eval A (A.embed ∘ ρ) = A.embed (t.eval A.Q ρ) := by
  induction t with
  | plus s t ih jh => rw [Linear.eval,ih,jh]; rfl
  | scale k s ih => rw [Linear.eval,ih]; rfl
  | _ => rfl

/-- Interpreting rational parameters inside the larger sort preserves
    every mixed linear formula, including all quantified witnesses. -/
theorem rational_iff (A : Axis) (p : Formula Γ) (σ : Γ) (ρ : Nat → A.Q.V) :
    p.holds A.Q ρ σ ↔ p.holds A (A.embed ∘ ρ) σ := by
  apply transfer
  intro t _ i
  rw [eval_embed]
  rfl

end Formula
end InvarGenT.Rational

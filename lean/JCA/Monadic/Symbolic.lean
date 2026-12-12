import JCA.Monadic.Eliminate
import JCA.Words.System

namespace JCA.Monadic

/-- The unknowns in X supply the words of the answer pattern.
    The natural numbers name private suffixes of a single implication. -/
abbrev Token (A X : Type) := A ⊕ (X ⊕ Nat)
abbrev Table (A C H X : Type) := Rows (Token A X) C H
abbrev Entry (A C H X : Type) := Term (Token A X) C H
abbrev Branches (A X : Type) := List (Words.System A (X ⊕ Nat))

variable {A C H X : Type}

def expand (σ : X → List A) (τ : Nat → List A) (t : Entry A C H X) : Term A C H :=
  ⟨Words.eval (Sum.elim σ τ) t.word,t.leaf⟩

def realize (σ : X → List A) (τ : Nat → List A) (es : Table A C H X) : Rows A C H :=
  es.map fun p => (expand σ τ p.1,expand σ τ p.2)

theorem realize_cons (σ : X → List A) (τ : Nat → List A) (a b : Entry A C H X) (es) :
    realize σ τ ((a,b)::es) = (expand σ τ a,expand σ τ b)::realize σ τ es := rfl

def Agrees (k : Nat) (τ ρ : Nat → List A) := ∀ i, i < k → τ i = ρ i

def Scoped (k : Nat) (es : Table A C H X) :=
  ∀ (σ : X → List A) τ ρ, Agrees k τ ρ → realize σ τ es = realize σ ρ es

def Possible (σ : X → List A) (τ : Nat → List A) (k : Nat) (bs : Branches A X) :=
  ∃ sys ∈ bs, ∃ ρ, Agrees k τ ρ ∧ Words.Satisfies (Sum.elim σ ρ) sys

def gap (k : Nat) : Token A X := .inr (.inr k)

@[simp] theorem gap_eval (k : Nat) (σ : X → List A) (τ : Nat → List A) :
    Words.eval (Sum.elim σ τ) [gap k] = τ k := by simp [gap]

theorem Agrees.lower {k} {τ ρ : Nat → List A} (e : Agrees (k+1) τ ρ) :
    Agrees k τ ρ := fun i lt => e _ (by omega)

theorem scoped_cons {k} {a b : Entry A C H X} {es}
    (ok : Scoped k ((a,b)::es)) :
    Scoped k es ∧ ∀ σ τ ρ, Agrees k τ ρ →
      expand σ τ a = expand σ ρ a ∧ expand σ τ b = expand σ ρ b := by
  constructor
  · intro σ τ ρ h
    exact (List.cons.inj (ok σ τ ρ h)).2
  · intro σ τ ρ h
    exact Prod.mk.inj (List.cons.inj (ok σ τ ρ h)).1

variable [DecidableEq H]

theorem expand_bind (σ : X → List A) (τ : Nat → List A) (t : Entry A C H X) (x k e) :
    expand σ τ (t.bind x [gap k] e) = (expand σ τ t).bind x (τ k) e := by
  obtain ⟨w,c|y⟩ := t
  · rfl
  · by_cases eq : y = x <;> simp [Term.bind,eq,expand]

theorem realize_bound (σ : X → List A) (τ : Nat → List A) (es : Table A C H X) (x k e) :
    realize σ τ (bound x [gap k] e es) = bound x (τ k) e (realize σ τ es) := by
  simp only [realize,bound,List.map_map,Function.comp_def,expand_bind]

theorem Scoped.next {k} {es : Table A C H X} (ok : Scoped k es) (x e) :
    Scoped (k+1) (bound x [gap k] e es) := by
  intro σ τ ρ h
  rw [realize_bound,realize_bound,ok _ _ _ h.lower,h k (by omega)]

end JCA.Monadic

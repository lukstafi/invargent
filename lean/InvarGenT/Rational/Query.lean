import InvarGenT.Rational.Normalize
import InvarGenT.Rational.Free

namespace InvarGenT.Rational

/-- A query expresses the *satisfiability* question sent to the solver.
    Hence an ordinary validity check negates its goal first. -/
inductive Query : Type → Type 1 where
  | cmp {Γ : Type} (ι : Γ → Integers) (s t : Term) : Query Γ
  | test {Γ : Type} (p : Γ → Prop) : Query Γ
  | neg {Γ : Type} (p : Query Γ) : Query Γ
  | both {Γ : Type} (p q : Query Γ) : Query Γ
  | someNum {Γ : Type} (p : Query Γ) : Query Γ
  | someShared {Γ I : Type} (p : Query (Γ × I)) : Query Γ

namespace Query
variable {Γ I : Type}

def holds (A : Numbers) (ρ : Nat → A.V) : {Γ : Type} → Query Γ → Γ → Prop
  | _, .cmp ι s t, σ => A.le (s.eval A ρ (ι σ)) (t.eval A ρ (ι σ))
  | _, .test p, σ => p σ
  | _, .neg p, σ => ¬ p.holds A ρ σ
  | _, .both p q, σ => p.holds A ρ σ ∧ q.holds A ρ σ
  | _, .someNum p, σ => ∃ x, p.holds A (push x ρ) σ
  | _, .someShared p, σ => ∃ i, p.holds A ρ (σ,i)

def Sat (A : Numbers) (p : Query Γ) := ∃ σ ρ, p.holds A ρ σ
def Valid (A : Numbers) (p : Query Γ) := ∀ σ ρ, p.holds A ρ σ

def either (p q : Query Γ) : Query Γ := .neg (.both (.neg p) (.neg q))
def imp (p q : Query Γ) : Query Γ := .neg (.both p (.neg q))
def allNum (p : Query Γ) : Query Γ := .neg (.someNum (.neg p))
def allShared (p : Query (Γ × I)) : Query Γ := .neg (.someShared (.neg p))
def eq (ι : Γ → Integers) (s t : Term) : Query Γ := .both (.cmp ι s t) (.cmp ι t s)
def lt (ι : Γ → Integers) (s t : Term) : Query Γ := .neg (.cmp ι t s)

def affine (ι : Γ → Integers) (a : Affine) : Formula Γ :=
  .cmp a.body fun σ => -a.bias (ι σ)

/-- Only the difference of the two sides has to be linear. -/
def compile : {Γ : Type} → Query Γ → Option (Formula Γ)
  | _, .cmp ι s t => Option.map (affine ι) (Sum.linear (s.normalize.subtract t.normalize))
  | _, .test p => some (.test p)
  | _, .neg p => Formula.neg <$> p.compile
  | _, .both p q => Formula.both <$> p.compile <*> q.compile
  | _, .someNum p => Formula.someNum <$> p.compile
  | _, .someShared p => Formula.someShared <$> p.compile

theorem compile_iff (A : Numbers) {p : Query Γ} {f : Formula Γ} (h : p.compile = some f)
    (ρ : Nat → A.V) (σ : Γ) : f.holds A.toAxis ρ σ ↔ p.holds A ρ σ := by
  induction p generalizing ρ with
  | cmp ι s t =>
    cases eq : Sum.linear (s.normalize.subtract t.normalize) <;> simp [compile,eq] at h
    subst f
    rw [holds,← Term.subtract_test,← Sum.linear_eval A ρ (ι σ) eq,Affine.eval,A.shift,
      A.zero_left,A.neg_cast]
    rfl
  | test => cases h; rfl
  | neg p ih =>
    obtain ⟨f,hf,rfl⟩ := Option.map_eq_some.mp h
    exact not_congr (ih hf ρ σ)
  | both p q ih jh =>
    cases hp : p.compile <;> cases hq : q.compile <;> simp [compile,hp,hq,Seq.seq] at h
    subst f
    exact and_congr (ih hp ρ σ) (jh hq ρ σ)
  | someNum p ih =>
    obtain ⟨f,hf,rfl⟩ := Option.map_eq_some.mp h
    exact exists_congr (fun v => ih hf (push v ρ) σ)
  | someShared p ih =>
    obtain ⟨f,hf,rfl⟩ := Option.map_eq_some.mp h
    exact exists_congr (fun i => ih hf ρ (σ,i))

theorem compile_sat (A : Numbers) {p : Query Γ} {f : Formula Γ} (h : p.compile = some f) :
    f.Sat A.toAxis ↔ p.Sat A :=
  exists_congr fun σ => exists_congr fun ρ => compile_iff A h ρ σ

theorem linear_sat (A : Numbers) {p : Query Γ} (linear : p.compile.isSome) :
    p.Sat A.fractions ↔ p.Sat A := by
  obtain ⟨f,h⟩ := Option.isSome_iff_exists.mp linear
  exact (compile_sat A.fractions h).symm.trans
    ((Formula.sat_iff A.Q A.toAxis f).trans (compile_sat A h))

theorem linear_iff (A : Numbers) {p : Query Γ} (linear : p.compile.isSome)
    (σ : Γ) (ρ : Nat → A.Q.V) :
    p.holds A.fractions ρ σ ↔ p.holds A (A.embed ∘ ρ) σ := by
  obtain ⟨f,h⟩ := Option.isSome_iff_exists.mp linear
  exact (compile_iff A.fractions h ρ σ).symm.trans
    ((f.rational_iff A.toAxis σ ρ).trans (compile_iff A h _ σ))

end Query
end InvarGenT.Rational

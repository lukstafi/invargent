import InvarGenT.Rational.Query

namespace InvarGenT.Rational.Query
variable {Γ : Type}

/-- Polarity of the satisfiability formula, after expanding all helpers.
    Positive existential witnesses embed into Real. A negative occurrence
    would instead require a Real witness to be rational. -/
def directed (forward : Bool) : {Γ : Type} → Query Γ → Bool
  | _, .cmp .. | _, .test .. => true
  | _, .neg p => directed (!forward) p
  | _, .both p q => directed forward p && directed forward q
  | _, .someNum p => forward && directed forward p
  | _, .someShared p => directed forward p

def Goes (forward : Bool) (p q : Prop) := if forward then p → q else q → p

theorem restrict (A : Numbers) {p : Query Γ} {forward : Bool} (h : p.directed forward)
    (ρ : Nat → A.Q.V) (σ : Γ) :
    Goes forward (p.holds A.fractions ρ σ) (p.holds A (A.embed ∘ ρ) σ) := by
  induction p generalizing forward ρ with
  | cmp ι s t =>
    rw [holds,holds,Term.eval_embed,Term.eval_embed]
    cases forward <;> exact id
  | test => cases forward <;> exact id
  | neg p ih =>
    specialize ih (forward := !forward) h ρ σ
    cases forward <;> exact mt ih
  | both p q ih jh =>
    obtain ⟨hp,hq⟩ := Bool.and_eq_true _ _ |>.mp h
    cases forward <;> exact fun z => ⟨ih hp ρ σ z.1,jh hq ρ σ z.2⟩
  | someNum p ih =>
    obtain ⟨rfl,hp⟩ := Bool.and_eq_true _ _ |>.mp h
    rintro ⟨x,hx⟩
    have same : push (A.embed x) (A.embed ∘ ρ) = A.embed ∘ (push x ρ) := by
      funext i; cases i <;> rfl
    refine ⟨A.embed x,?_⟩
    rw [same]; exact ih hp _ σ hx
  | someShared p ih =>
    cases forward <;> exact fun ⟨i,hi⟩ => ⟨i,ih h ρ (σ,i) hi⟩

theorem directed_sat (A : Numbers) {p : Query Γ} (h : p.directed true) :
    p.Sat A.fractions → p.Sat A := by
  rintro ⟨σ,ρ,t⟩
  exact ⟨σ,A.embed ∘ ρ,restrict A h ρ σ t⟩

/-- The universal case admits products of any degree. -/
theorem directed_valid (A : Numbers) {p : Query Γ} (h : p.directed false) :
    p.Valid A → p.Valid A.fractions := by
  intro ok σ ρ
  exact restrict A h ρ σ (ok σ (A.embed ∘ ρ))

theorem counter_iff (A : Numbers) (p : Query Γ) : ¬ p.neg.Sat A ↔ p.Valid A := by
  simp [Sat,Valid,holds]

theorem linear_valid (A : Numbers) {p : Query Γ} (linear : p.compile.isSome) :
    p.Valid A.fractions ↔ p.Valid A := by
  rw [← counter_iff,← counter_iff]
  refine not_congr (linear_sat A ?_)
  cases h : p.compile <;> simp_all [compile]

end InvarGenT.Rational.Query

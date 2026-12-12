import InvarGenT.Rational.Mesh

namespace InvarGenT.Rational

def Signed (pos : Bool) (p : Prop) := if pos then p else ¬ p

theorem signed_neg (pos : Bool) (p : Prop) :
    Signed pos (¬ p) ↔ Signed (!pos) p := by cases pos <;> simp [Signed]

theorem signed_iff {p q : Prop} (pos : Bool) (eq : p ↔ q) :
    Signed pos p ↔ Signed pos q := by cases pos <;> simp [Signed,eq]

/-- Additional acceptance regime for the SAT direction. Every nonlinear
    comparison must be strict at its occurrence. Negative existential
    subformulas must already be linear. -/
def Query.robust (pos : Bool) : {Γ : Type} → Query Γ → Bool
  | _, .cmp ι s t => !pos || (Query.cmp ι s t).compile.isSome
  | _, .test _ => true
  | _, .neg p => robust (!pos) p
  | _, .both p q => robust pos p && robust pos q
  | _, .someNum p => if pos then robust true p else p.someNum.compile.isSome
  | _, .someShared p => if pos then robust true p else p.someShared.compile.isSome

/-- Over a real solution, find a linear formula true there whose every
    rational solution satisfies the original formula. Shared values may
    also be constrained by that formula. -/
structure Cover (M : Numbers) {Γ : Type} (pos : Bool) (p : Query Γ) : Prop where
  embed : ∀ σ τ, Signed pos (p.holds M.fractions τ σ) →
    Signed pos (p.holds M (M.embed ∘ τ) σ)
  witness : ∀ σ ρ, Signed pos (p.holds M ρ σ) →
    ∃ f : Formula Γ, f.holds M.toAxis ρ σ ∧
      ∀ σ' τ, f.holds M.Q τ σ' → Signed pos (p.holds M.fractions τ σ')

namespace Cover
variable {M : Numbers} {Γ I : Type} {pos : Bool} {p q : Query Γ}

theorem linear (M : Numbers) (pos : Bool) (ok : p.compile.isSome) : Cover M pos p := by
  constructor
  · exact fun σ τ => (signed_iff pos (Query.linear_iff M ok σ τ)).mp
  · intro σ ρ h
    obtain ⟨f,hf⟩ := Option.isSome_iff_exists.mp ok
    cases pos with
    | true =>
      exact ⟨f,(Query.compile_iff M hf _ _).mpr h,fun _ _ =>
        (Query.compile_iff M.fractions hf _ _).mp⟩
    | false =>
      exact ⟨.neg f,(not_congr (Query.compile_iff M hf _ _)).mpr h,fun _ _ =>
        (not_congr (Query.compile_iff M.fractions hf _ _)).mp⟩

theorem strict (order : M.Positive) (arch : M.Archimedean) (ι : Γ → Integers) (s t : Term) :
    Cover M false (.cmp ι s t) := by
  constructor
  · intro σ τ h
    exact mt (Query.restrict M (p := .cmp ι s t) (forward := false) rfl τ σ) h
  · intro σ ρ h
    change ¬ M.le (s.eval M ρ (ι σ)) (t.eval M ρ (ι σ)) at h
    obtain ⟨ε,positive,stable⟩ := Term.persist order h
    obtain ⟨d,pos,fine⟩ := arch ε positive
    refine ⟨.both (.test (· = σ)) (Formula.mesh M.toAxis ρ d (s.slots ++ t.slots)),
      ⟨rfl,Formula.mesh_point ..⟩,?_⟩
    intro σ' τ test
    obtain ⟨eq,m⟩ := test
    change σ' = σ at eq
    subst σ'
    have near := Formula.mesh_near pos fine m
    exact fun invalid => stable (M.embed ∘ τ) near
      (Query.restrict M (p := .cmp ι s t) (forward := true) rfl τ σ invalid)

theorem neg (old : Cover M (!pos) p) : Cover M pos (.neg p) := by
  constructor
  · exact fun σ τ h => (signed_neg ..).mpr (old.embed σ τ ((signed_neg ..).mp h))
  · intro σ ρ h
    obtain ⟨f,real,guard⟩ := old.witness σ ρ ((signed_neg ..).mp h)
    exact ⟨f,real,fun u τ h => (signed_neg ..).mpr (guard u τ h)⟩

theorem both (left : Cover M pos p) (right : Cover M pos q) :
    Cover M pos (.both p q) := by
  cases pos with
  | true =>
    constructor
    · exact fun σ τ h => ⟨left.embed σ τ h.1,right.embed σ τ h.2⟩
    · intro σ ρ h
      obtain ⟨f,real,guard⟩ := left.witness σ ρ h.1
      obtain ⟨g,true_,force⟩ := right.witness σ ρ h.2
      exact ⟨.both f g,⟨real,true_⟩,fun u τ pass =>
        ⟨guard u τ pass.1,force u τ pass.2⟩⟩
  | false =>
    constructor
    · intro σ τ h pass
      by_cases l : p.holds M.fractions τ σ
      · exact right.embed σ τ (fun r => h ⟨l,r⟩) pass.2
      · exact left.embed σ τ l pass.1
    · intro σ ρ h
      by_cases l : p.holds M ρ σ
      · obtain ⟨f,real,guard⟩ := right.witness σ ρ (fun r => h ⟨l,r⟩)
        exact ⟨f,real,fun u τ ok pass => guard u τ ok pass.2⟩
      · obtain ⟨f,real,guard⟩ := left.witness σ ρ l
        exact ⟨f,real,fun u τ ok pass => guard u τ ok pass.1⟩

theorem someNum (inner : Cover M true p) : Cover M true (.someNum p) := by
  constructor
  · rintro σ τ ⟨x,h⟩
    refine ⟨M.embed x,?_⟩
    have eq : push (M.embed x) (M.embed ∘ τ) = M.embed ∘ push x τ := by
      funext i; cases i <;> rfl
    rw [eq]
    exact inner.embed σ _ h
  · rintro σ ρ ⟨x,h⟩
    obtain ⟨f,real,guard⟩ := inner.witness σ (push x ρ) h
    exact ⟨.someNum f,⟨x,real⟩,fun u τ ⟨y,ok⟩ => ⟨y,guard u (push y τ) ok⟩⟩

theorem someShared {p : Query (Γ × I)} (inner : Cover M true p) :
    Cover M true (.someShared p) := by
  constructor
  · exact fun σ τ ⟨i,h⟩ => ⟨i,inner.embed (σ,i) τ h⟩
  · rintro σ ρ ⟨i,h⟩
    obtain ⟨f,real,guard⟩ := inner.witness (σ,i) ρ h
    exact ⟨.someShared f,⟨i,real⟩,fun u τ ⟨j,ok⟩ => ⟨j,guard (u,j) τ ok⟩⟩

end Cover
end InvarGenT.Rational

namespace InvarGenT.Rational.Query
variable {M : Numbers} {Γ : Type} {p : Query Γ}

theorem coverage (order : M.Positive) (arch : M.Archimedean) {pos : Bool} (ok : p.robust pos) :
    Cover M pos p := by
  induction p generalizing pos with
  | cmp ι s t =>
    cases pos with
    | true => exact Cover.linear M true (by simpa [robust] using ok)
    | false => exact Cover.strict order arch ι s t
  | test => exact Cover.linear M pos rfl
  | neg p ih => exact Cover.neg (ih ok)
  | both p q ih jh =>
    obtain ⟨l,r⟩ := Bool.and_eq_true _ _ |>.mp ok
    exact Cover.both (ih l) (jh r)
  | someNum p ih =>
    cases pos with
    | true => exact Cover.someNum (ih ok)
    | false => exact Cover.linear M false ok
  | someShared p ih =>
    cases pos with
    | true => exact Cover.someShared (ih ok)
    | false => exact Cover.linear M false ok

/-- A SAT result can transfer even in the presence of products.
    A linear part may include weak comparisons and equalities. -/
theorem robust_sat (order : M.Positive) (arch : M.Archimedean) (ok : p.robust true) :
    p.Sat M.fractions ↔ p.Sat M := by
  have passes := coverage order arch ok
  constructor
  · rintro ⟨σ,τ,h⟩
    exact ⟨σ,M.embed ∘ τ,passes.embed σ τ h⟩
  · rintro ⟨σ,ρ,h⟩
    obtain ⟨f,real,guard⟩ := passes.witness σ ρ h
    obtain ⟨u,τ,hit⟩ := (f.sat_iff M.toAxis M.Q).mp ⟨σ,ρ,real⟩
    exact ⟨u,τ,guard u τ hit⟩

theorem robust_valid (order : M.Positive) (arch : M.Archimedean) (ok : p.robust false) :
    p.Valid M.fractions ↔ p.Valid M := by
  rw [← counter_iff,← counter_iff]
  exact not_congr (robust_sat order arch ok)

end InvarGenT.Rational.Query

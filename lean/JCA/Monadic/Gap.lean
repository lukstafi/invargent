import JCA.Monadic.Emit

namespace JCA.Monadic

variable {A C H X : Type} {k : Nat} {a b : Entry A C H X}
   {σ : X → List A} {τ : Nat → List A} {bs : Branches A X}

def Stable (k : Nat) (a : Entry A C H X) :=
  ∀ (σ : X → List A) τ ρ, Agrees k τ ρ → expand σ τ a = expand σ ρ a

theorem fixed (l : Stable k a) (r : Stable k b) :
    Possible σ τ k (require a.word b.word bs) ↔
      (expand σ τ a).word = (expand σ τ b).word ∧ Possible σ τ k bs := by
  rw [require_iff]
  constructor
  · rintro ⟨s,m,ρ,h,eq,ok⟩
    refine ⟨?_,s,m,ρ,h,ok⟩
    rw [l σ τ ρ h,r σ τ ρ h]
    exact eq
  · rintro ⟨eq,s,m,ρ,h,ok⟩
    rw [l σ τ ρ h,r σ τ ρ h] at eq
    exact ⟨s,m,ρ,h,eq,ok⟩

/-- The next free coordinate is an existentially chosen suffix.
    All earlier guesses keep their meanings. -/
theorem fresh_gap (l : Stable k a) (r : Stable k b) :
    Possible σ τ k (require (a.word ++ [gap k]) b.word bs) ↔
      ∃ ρ, Agrees k τ ρ ∧ (expand σ τ b).word = (expand σ τ a).word ++ ρ k ∧
        Possible σ ρ (k+1) bs := by
  rw [require_iff]
  constructor
  · rintro ⟨s,m,ρ,h,eq,ok⟩
    refine ⟨ρ,h,?_,s,m,ρ,fun _ _ => rfl,ok⟩
    rw [l σ τ ρ h,r σ τ ρ h]
    rw [Words.eval_append,gap_eval] at eq
    exact eq.symm
  · rintro ⟨ρ,h,eq,s,m,η,j,ok⟩
    have agree : Agrees k τ η := fun i hlt => (h i hlt).trans (j.lower i hlt)
    rw [l σ τ η agree,r σ τ η agree,j k (by omega)] at eq
    refine ⟨s,m,η,agree,?_,ok⟩
    rw [Words.eval_append,gap_eval]
    exact eq.symm

variable [DecidableEq H] [DecidableEq C]

theorem oriented_iff {fuel : Nat} {d c : Table A C H X}
    (l : Stable k a) (r : Stable k b) (sd : Scoped k d) (sc : Scoped k c)
    (ih : ∀ x ρ, Possible σ ρ (k+1)
      (emit fuel (k+1) (bound x [gap k] b.leaf d) (bound x [gap k] b.leaf c)) ↔
      Valid (realize σ ρ (bound x [gap k] b.leaf d))
        (realize σ ρ (bound x [gap k] b.leaf c))) :
    Possible σ τ k (orient (emit fuel) k a b d c) ↔
      Oriented (expand σ τ a) (expand σ τ b) (realize σ τ d) (realize σ τ c) := by
  unfold orient
  cases eq : a.leaf with
  | inl => simp [Possible,Oriented,expand,eq]
  | inr x =>
    rw [fresh_gap l r]
    constructor
    · rintro ⟨ρ,h,tail,ok⟩
      have good := (ih x ρ).mp ok
      rw [realize_bound,realize_bound,← sd _ _ _ h,← sc _ _ _ h] at good
      exact ⟨x,ρ k,eq,tail,good⟩
    · rintro ⟨y,u,leaf,tail,ok⟩
      obtain rfl := Sum.inr.inj (eq.symm.trans leaf)
      let ρ (i) := if i = k then u else τ i
      have h : Agrees k τ ρ := by intro i hi; simp [ρ,Nat.ne_of_lt hi]
      have atK : ρ k = u := if_pos rfl
      refine ⟨ρ,h,by rw [atK]; exact tail,(ih _ ρ).mpr ?_⟩
      rw [realize_bound,realize_bound,← sd _ _ _ h,← sc _ _ _ h,atK]
      exact ok

end JCA.Monadic

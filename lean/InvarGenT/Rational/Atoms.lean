import InvarGenT.Rational.Polarity

namespace InvarGenT.Rational

namespace Query
variable {Γ I : Type} (A : Numbers) (ρ : Nat → A.V) (σ : Γ)

@[simp] theorem holds_either (p q : Query Γ) :
    (p.either q).holds A ρ σ ↔ p.holds A ρ σ ∨ q.holds A ρ σ := by
  simp [either,holds,Classical.or_iff_not_imp_left]

@[simp] theorem holds_imp (p q : Query Γ) :
    (p.imp q).holds A ρ σ ↔ (p.holds A ρ σ → q.holds A ρ σ) := by simp [imp,holds]

@[simp] theorem holds_allNum (p : Query Γ) :
    p.allNum.holds A ρ σ ↔ ∀ x, p.holds A (push x ρ) σ := by simp [allNum,holds]

@[simp] theorem holds_allShared (p : Query (Γ × I)) :
    p.allShared.holds A ρ σ ↔ ∀ i, p.holds A ρ (σ,i) := by simp [allShared,holds]

@[simp] theorem holds_eq (ι : Γ → Integers) (s t : Term) :
    (eq ι s t).holds A ρ σ ↔ s.eval A ρ (ι σ) = t.eval A ρ (ι σ) := by
  exact ⟨fun h => A.antisymm h.1 h.2,fun h => by simp [eq,holds,h,A.refl]⟩

@[simp] theorem holds_lt (ι : Γ → Integers) (s t : Term) :
    (lt ι s t).holds A ρ σ ↔ ¬ A.le (t.eval A ρ (ι σ)) (s.eval A ρ (ι σ)) := Iff.rfl

end Query

namespace Axis
variable (A : Axis)

def isMax (x y z : A.V) :=
  A.le x z ∧ A.le y z ∧ ∀ v, A.le x v → A.le y v → A.le z v

theorem max_iff (x y z : A.V) :
    A.isMax x y z ↔ A.le x z ∧ A.le y z ∧ (x = z ∨ y = z) := by
  constructor
  · rintro ⟨p,q,least⟩
    rcases A.total x y with h|h
    · exact ⟨p,q,.inr (A.antisymm q (least y h (A.refl _)))⟩
    · exact ⟨p,q,.inl (A.antisymm p (least x (A.refl _) h))⟩
  · rintro ⟨p,q,rfl|rfl⟩
    · exact ⟨p,q,fun _ h _ => h⟩
    · exact ⟨p,q,fun _ _ h => h⟩

def minLE (x y z : A.V) := ∀ v, A.le v x → A.le v y → A.le v z

theorem min_iff (x y z : A.V) : A.minLE x y z ↔ A.le x z ∨ A.le y z := by
  constructor
  · intro h
    rcases A.total x y with p|p
    · exact .inl (h x (A.refl _) p)
    · exact .inr (h y p (A.refl _))
  · rintro (h|h)
    · exact fun _ p _ => A.trans p h
    · exact fun _ _ p => A.trans p h

end Axis

/-- Numeric atoms of Smt.num_atom, the branch key graph, and two
    operations from linear SMT declarations. -/
inductive Atom where
  | eq (s t : Term)
  | le (s t : Term)
  | opti (s t : Term)
  | subopti (s t : Term)
  | branch (v s t yes no : Term)
  | integral (s : Term)
  | floor (s : Term) (i : Nat)
deriving Repr

namespace Term

def rename (k h : Nat → Nat) : Term → Term
  | .var (.num i) => .var (.num (k i))
  | .var (.int i) => .var (.int (h i))
  | .rat n d pos => .rat n d pos
  | .plus s t => .plus (s.rename k h) (t.rename k h)
  | .times s t => .times (s.rename k h) (t.rename k h)

theorem rename_eval (A : Numbers) (ρ : Nat → A.V) (ι : Integers)
    (s : Term) (k h : Nat → Nat) :
    (s.rename k h).eval A ρ ι = s.eval A (ρ ∘ k) (ι ∘ h) := by
  induction s with
  | var v => cases v <;> rfl
  | rat => rfl
  | plus s t ih jh | times s t ih jh => rw [rename,eval,ih,jh]; rfl

end Term

namespace Atom

def holds (A : Numbers) (ρ : Nat → A.V) (ι : Integers) : Atom → Prop
  | .eq s t => s.eval A ρ ι = t.eval A ρ ι
  | .le s t => A.le (s.eval A ρ ι) (t.eval A ρ ι)
  | .opti s t => A.isMax (s.eval A ρ ι) (t.eval A ρ ι) (A.cast 0)
  | .subopti s t => A.minLE (s.eval A ρ ι) (t.eval A ρ ι) (A.cast 0)
  | .branch v s t y n =>
    (¬ A.le (t.eval A ρ ι) (s.eval A ρ ι) → v.eval A ρ ι = y.eval A ρ ι) ∧
    (A.le (t.eval A ρ ι) (s.eval A ρ ι) → v.eval A ρ ι = n.eval A ρ ι)
  | .integral s => ∃ i, s.eval A ρ ι = A.cast i
  | .floor s i => A.le (A.cast (ι i)) (s.eval A ρ ι) ∧
    ¬ A.le (A.cast (ι i+1)) (s.eval A ρ ι)

def emit {Γ : Type} (ι : Γ → Integers) : Atom → Query Γ
  | .eq s t => .eq ι s t
  | .le s t => .cmp ι s t
  | .opti s t =>
    .both (.cmp ι s (.whole 0)) (.both (.cmp ι t (.whole 0))
      (.either (.eq ι s (.whole 0)) (.eq ι t (.whole 0))))
  | .subopti s t => .either (.cmp ι s (.whole 0)) (.cmp ι t (.whole 0))
  | .branch v s t y n =>
    .both (.imp (.lt ι s t) (.eq ι v y)) (.imp (.cmp ι t s) (.eq ι v n))
  | .floor s i =>
    .both (.cmp ι (.var (.int i)) s) (.lt ι s (.plus (.var (.int i)) (.whole 1)))
  | .integral s => .someShared (I := Int)
    (.eq (fun (σ,i) => push i (ι σ)) (s.rename id Nat.succ) (.var (.int 0)))

theorem emit_iff {Γ : Type} (A : Numbers) (ρ : Nat → A.V) (σ : Γ)
    (ι : Γ → Integers) (a : Atom) :
    (a.emit ι).holds A ρ σ ↔ a.holds A ρ (ι σ) := by
  cases a with
  | integral s =>
    rw [emit,Query.holds,holds]
    apply exists_congr
    intro i
    rw [Query.holds_eq,Term.rename_eval]
    rfl
  | floor s i =>
    rw [emit,Query.holds,Query.holds_lt,Query.holds,holds]
    simp [Term.eval,Ref.eval,Term.whole_eval,A.cast_add]
  | _ => simp [emit,holds,Query.holds,Term.whole_eval,A.max_iff,A.min_iff]

end Atom
end InvarGenT.Rational

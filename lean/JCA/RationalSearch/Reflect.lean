import JCA.RationalSearch.Compress

namespace JCA.RationalSearch

/-- Two distinct labels suffice to separate arbitrary parameters.
    Neither label needs to be nullary. -/
structure Alphabet (S : Type) where
  a : S
  b : S
  ne : a ≠ b

namespace Sample
variable {S V : Type} {rank : S → Nat}
    (W : Sample rank V) (θ : V → Rational.Tree rank)

def Agree (x y : Rational.Tree rank) :=
  ∀ β, tree (W.graph θ β) (W.code θ x) = tree (W.graph θ β) (W.code θ y)

theorem Agree.symm {W : Sample rank V} {θ : V → Rational.Tree rank}
    {x y : Rational.Tree rank} (h : W.Agree θ x y) : W.Agree θ y x :=
  fun β => (h β).symm

theorem heads {x y : Rational.Tree rank} (same : W.Agree θ x y) (β : W.State → S) :
    (W.graph θ β (W.code θ x)).1 = (W.graph θ β (W.code θ y)).1 := by
  have e := same β
  rw [unfold_tree,unfold_tree _ (W.code θ y)] at e
  exact (Rational.Tree.node.inj e).1

variable (A : Alphabet S)

include A in
theorem constrained {x y : Rational.Tree rank} (same : W.Agree θ x y)
    (diff : W.code θ x ≠ W.code θ y) : W.Built θ (W.code θ x) := by
  apply Classical.byContradiction
  intro free
  let β := fun i => if i = W.code θ x then A.a else A.b
  let γ := fun _ : W.State => A.b
  have hb := W.heads θ same β
  have hc := W.heads θ same γ
  rw [W.free θ β _ free] at hb
  rw [W.free θ γ _ free] at hc
  have eq : (W.graph θ β (W.code θ y)).1 = (W.graph θ γ (W.code θ y)).1 := by
    simp only [graph,β,γ]
    split <;> simp [Ne.symm diff]
  exact A.ne ((show A.a = β (W.code θ x) from (if_pos rfl).symm).trans
    (hb.trans (eq.trans hc.symm)))

def Rel (x y : Rational.Tree rank) :=
  x = y ∨ (x ∈ W.values θ ∧ y ∈ W.values θ ∧ W.Agree θ x y)

include A in
theorem bisimulation : Rational.Tree.Bisimulation (W.Rel θ) := by
  rintro x y (rfl | ⟨mx,my,same⟩)
  · obtain ⟨g,a,rfl⟩ := Rational.Tree.cases x
    exact ⟨g,a,a,rfl,rfl,fun _ => .inl rfl⟩
  by_cases eq : W.code θ x = W.code θ y
  · obtain rfl := W.inject θ mx my eq
    obtain ⟨g,a,rfl⟩ := Rational.Tree.cases x
    exact ⟨g,a,a,rfl,rfl,fun _ => .inl rfl⟩
  obtain ⟨f,a,ma,ka⟩ := W.constrained θ A same eq
  obtain ⟨g,b,mb,kb⟩ := W.constrained θ A same.symm (Ne.symm eq)
  have xa := W.inject θ (W.marked θ ma) mx ka
  have yb := W.inject θ (W.marked θ mb) my kb
  subst x
  subst y
  have roots := W.heads θ same (fun _ => A.a)
  rw [W.fixed θ _ ma,W.fixed θ _ mb] at roots
  change f = g at roots
  subst g
  refine ⟨f,fun i => Rational.eval θ (a i),fun i => Rational.eval θ (b i),rfl,rfl,?_⟩
  intro i
  refine .inr ⟨W.marked θ (W.closed ma i),W.marked θ (W.closed mb i),?_⟩
  intro β
  have e := same β
  rw [unfold_tree,unfold_tree _ (W.code θ (Rational.eval θ (.node f b))),
    W.fixed θ _ ma,W.fixed θ _ mb] at e
  exact congrFun (eq_of_heq (Rational.Tree.node.inj e).2) i

include A in
theorem reflect {x y : Rational.Tree rank} (mx : x ∈ W.values θ) (my : y ∈ W.values θ)
    (same : W.Agree θ x y) : x = y :=
  Rational.Tree.bisim _ (W.bisimulation θ A) (.inr ⟨mx,my,same⟩)

end Sample
end JCA.RationalSearch

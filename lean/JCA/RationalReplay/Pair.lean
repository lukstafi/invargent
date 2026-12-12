import JCA.Rational

namespace JCA.RationalReplay
variable {S Q : Type} {rank : S → Nat} (l r : Q → Rational.Tree rank)

/-- A relation may reproduce a slot or a constructor whose corresponding
    children are again related. The relation can contain cycles. -/
def Generated (x y : Rational.Tree rank) :=
  ∃ R : Rational.Tree rank → Rational.Tree rank → Prop, R x y ∧
    ∀ a b, R a b →
      (∃ q, a = l q ∧ b = r q) ∨ ∃ f xs ys,
        a = Rational.Tree.node f xs ∧ b = Rational.Tree.node f ys ∧ ∀ i, R (xs i) (ys i)

/-- The inductive version requires a finite derivation. -/
inductive GeneratedF : Rational.Tree rank → Rational.Tree rank → Prop where
  | slot (q : Q) : GeneratedF (l q) (r q)
  | node (f : S) (xs ys : Fin (rank f) → Rational.Tree rank)
      (each : ∀ i, GeneratedF (xs i) (ys i)) :
      GeneratedF (Rational.Tree.node f xs) (Rational.Tree.node f ys)

variable {l r} {x y : Rational.Tree rank}

theorem Generated.cases (h : Generated l r x y) :
    (∃ q, x = l q ∧ y = r q) ∨ ∃ f xs ys,
      x = Rational.Tree.node f xs ∧ y = Rational.Tree.node f ys ∧
        ∀ i, Generated l r (xs i) (ys i) := by
  obtain ⟨R,h,step⟩ := h
  rcases step x y h with slot | ⟨f,a,b,ea,eb,each⟩
  · exact Or.inl slot
  · exact Or.inr ⟨f,a,b,ea,eb,fun i => ⟨R,each i,step⟩⟩

theorem Generated.diagonal (x : Rational.Tree rank) : Generated l r x x := by
  refine ⟨Eq,rfl,?_⟩
  rintro t _ rfl
  obtain ⟨f,a,rfl⟩ := Rational.Tree.cases t
  exact Or.inr ⟨f,a,a,rfl,rfl,fun _ => rfl⟩

theorem GeneratedF.generated (h : GeneratedF l r x y) : Generated l r x y := by
  refine ⟨GeneratedF l r,h,?_⟩
  intro a b step
  cases step with
  | slot q => exact Or.inl ⟨q,rfl,rfl⟩
  | node f xs ys each => exact Or.inr ⟨f,xs,ys,rfl,rfl,each⟩

end JCA.RationalReplay

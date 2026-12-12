import JCA.Rational.Graph

namespace JCA.Rational
variable {S I : Type} {rank : S → Nat}

namespace Tree

def Bisimulation (R : Tree rank → Tree rank → Prop) :=
  ∀ x y, R x y → ∃ (f : S) (a b : Fin (rank f) → Tree rank),
    x = node f a ∧ y = node f b ∧ ∀ i, R (a i) (b i)

theorem bisim (R : Tree rank → Tree rank → Prop) (step : Bisimulation R)
    {x y : Tree rank} (h : R x y) : x = y := by
  apply ext
  intro path
  induction path generalizing x y with
  | nil =>
    obtain ⟨f,a,b,rfl,rfl,_⟩ := step x y h
    rfl
  | cons i path ih =>
    obtain ⟨f,a,b,rfl,rfl,next⟩ := step x y h
    by_cases hi : i < rank f
    · exact (child _ _ ⟨i,hi⟩ path).trans
        ((ih (next ⟨i,hi⟩)).trans (child _ _ ⟨i,hi⟩ path).symm)
    · simp only [node,layer,dif_neg hi]

/-- Acyclicity of the state graph is unnecessary. An observation
    at a fixed path only needs one unfolding per step of that path. -/
theorem unique (δ : I → Σ f, Fin (rank f) → I) (x y : I → Tree rank)
    (hx : ∀ i, x i = node (δ i).1 (fun j => x ((δ i).2 j)))
    (hy : ∀ i, y i = node (δ i).1 (fun j => y ((δ i).2 j))) : x = y := by
  funext i
  apply bisim (fun a b => ∃ k, a = x k ∧ b = y k) _ ⟨i,rfl,rfl⟩
  rintro _ _ ⟨k,rfl,rfl⟩
  exact ⟨_,_,_,hx k,hy k,fun j => ⟨(δ k).2 j,rfl,rfl⟩⟩

theorem unique_coiter (δ : I → Σ f, Fin (rank f) → I) (xs : List I) (all : ∀ i, i ∈ xs)
    (v : I → Tree rank) (hv : ∀ i, v i = node (δ i).1 (fun j => v ((δ i).2 j))) :
    v = coiter δ xs all :=
  unique δ _ _ hv (unfold_coiter δ xs all)

end Tree

end JCA.Rational

import JCA.Maximal.Samples

namespace JCA.Maximal.Samples
open Pattern

variable {S X Y I : Type} {rank : S → Nat} {n : Nat}
    {Q : Tuple rank n X} {tests : I → X → Tree rank}

/-- Every equation on visible columns that the sample forces must
    already hold for arbitrary independent assignments to those columns. -/
theorem factor (e : Exact Q tests) (σ : X → Pattern rank Y)
    (sample : ∀ i, ∃ ρ, ∀ x, tests i x = (σ x).eval ρ) (θ : X → Tree rank) :
    ∃ ρ, ∀ x, Visible Q x → θ x = (σ x).eval ρ := by
  have hit : ∀ i, inst (fun j => (Q j).sub σ) (row Q (tests i)) := by
    intro i
    obtain ⟨ρ,h⟩ := sample i
    exact ⟨ρ,fun j => by rw [row,eval_sub,← funext h]⟩
  obtain ⟨ρ,h⟩ := e _ _ hit _ ⟨θ,fun _ => rfl⟩
  refine ⟨ρ,?_⟩
  rintro x ⟨i,o⟩
  exact recover o ((h i).trans (eval_sub ..))

theorem necessary (A : Alphabet rank) (e : Exact Q tests) : Separates Q tests := by
  classical
  constructor
  · intro x visible g
    apply Classical.byContradiction
    intro no
    have same (i) : ∃ ps, tests i x = Tree.node g ps := by
      apply Classical.byContradiction
      exact fun bad => no ⟨i,fun ps h => bad ⟨ps,h⟩⟩
    let σ := fun y => if y = x then Pattern.node (rank := rank) g (fun j => hole (.inr j))
      else hole (.inl y : X ⊕ Fin (rank g))
    have hit (i) : ∃ ρ, ∀ y, tests i y = (σ y).eval ρ := by
      obtain ⟨ps,eq⟩ := same i
      refine ⟨Sum.elim (tests i) ps,?_⟩
      intro y
      unfold σ
      split
      · rename_i h
        subst y
        exact eq
      · rfl
    obtain ⟨v,avoid⟩ := A.avoid g
    obtain ⟨_,h⟩ := factor e σ hit (fun _ => v)
    have bad := h x visible
    rw [show σ x = _ from if_pos rfl] at bad
    exact avoid _ bad
  · intro x y hx hy eq
    by_cases ne : x = y
    · exact ne
    let σ := fun z => hole (rank := rank) (if z = y then x else z)
    have hit (i) : ∃ ρ, ∀ z, tests i z = (σ z).eval ρ := by
      refine ⟨tests i,?_⟩
      intro z
      unfold σ
      split
      · rename_i h
        subst z
        exact (eq i).symm
      · rfl
    obtain ⟨a,b,ab⟩ := different A
    obtain ⟨ρ,h⟩ := factor e σ hit (fun z => if z = y then a else b)
    have same : σ x = σ y := by simp [σ,ne]
    have bad := ((h x hx).trans (congrArg (eval ρ) same)).trans (h y hy).symm
    simp [ne] at bad
    exact (ab bad.symm).elim

theorem exact_iff [Nonempty I] (A : Alphabet rank) :
    Exact Q tests ↔ Separates Q tests := ⟨necessary A,sufficient A⟩

theorem covers_iff [Nonempty I] (A : Alphabet rank) (s : Separates Q tests)
    (P : Tuple rank n Y) :
    Above (inst P) (inst Q) ↔ ∀ i, inst P (row Q (tests i)) :=
  ⟨fun h i => h _ ⟨tests i,fun _ => rfl⟩,sufficient A s _ P⟩

theorem projected_iff [Nonempty I] (A : Alphabet rank) (s : Separates Q tests)
    (E : Constraint rank (Fin n ⊕ Y)) :
    Above (projects E) (inst Q) ↔ ∀ i, projects E (row Q (tests i)) := by
  refine ⟨fun h i => h _ ⟨tests i,fun _ => rfl⟩,?_⟩
  intro hit
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨P,p⟩ := presents_of_sat (hit i)
  rw [p.eq] at hit ⊢
  exact sufficient A s _ P hit

end JCA.Maximal.Samples

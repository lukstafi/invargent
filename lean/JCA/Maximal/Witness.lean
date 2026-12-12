import JCA.Maximal.Order

namespace JCA.Maximal
open Pattern
variable {S X Y : Type} {rank : S → Nat} {n : Nat}

def public (μ : Fin n ⊕ X → Pattern rank (Fin n ⊕ X)) : Tuple rank n (Fin n ⊕ X) :=
  fun i => μ (.inl i)

theorem projects_mgu {E : Constraint rank (Fin n ⊕ X)}
    {μ : Fin n ⊕ X → Pattern rank (Fin n ⊕ X)} (ok : MGU E μ) :
    projects E = inst (public μ) := by
  funext g
  apply propext
  constructor
  · rintro ⟨b,h⟩
    obtain ⟨θ,eq⟩ := (ok.instances _).mp h
    exact ⟨θ,fun i => eq (.inl i)⟩
  · rintro ⟨θ,eq⟩
    refine ⟨fun x => (μ (.inr x)).eval θ,(ok.instances _).mpr ⟨θ,?_⟩⟩
    rintro (i|x)
    · exact eq i
    · rfl

/-- Terms for the private coordinates of F, over the public and private
    coordinates of E. The terms have to serve every solution of E. -/
def Witnesses (F : Constraint rank (Fin n ⊕ Y)) (E : Constraint rank (Fin n ⊕ X))
    (w : Y → Pattern rank (Fin n ⊕ X)) :=
  ∀ g x, Holds E (Sum.elim g x) →
    Holds F (Sum.elim g (fun y => (w y).eval (Sum.elim g x)))

variable {F : Constraint rank (Fin n ⊕ Y)} {E : Constraint rank (Fin n ⊕ X)}
  {μ : Fin n ⊕ X → Pattern rank (Fin n ⊕ X)}
  {ν : Fin n ⊕ Y → Pattern rank (Fin n ⊕ Y)}

def realize (ν : Fin n ⊕ Y → Pattern rank (Fin n ⊕ Y))
    (σ : Fin n ⊕ Y → Pattern rank (Fin n ⊕ X)) := fun y => (ν (.inr y)).sub σ

theorem realized (fromE : MGU E μ) (fromF : MGU F ν)
    {σ : Fin n ⊕ Y → Pattern rank (Fin n ⊕ X)}
    (matchPublic : ∀ i, ((public ν) i).sub σ = public μ i) :
    Witnesses F E (realize ν σ) := by
  intro g x solution
  let θ := Sum.elim g x
  refine (fromF.instances _).mpr ⟨fun y => (σ y).eval θ,?_⟩
  rintro (i|y)
  · rw [← eval_sub]
    change θ (.inl i) = (((public ν) i).sub σ).eval θ
    rw [matchPublic i]
    exact (congrFun (fromE.ground solution) (.inl i)).symm
  · exact eval_sub _ _ _

/-- The order by projected ground instances is exactly generality with
    term witnesses, even when the presentations have different private
    names or one of the presentations is inconsistent. -/
theorem witness_iff (A : Alphabet rank) :
    Above (projects F) (projects E) ↔ ∃ w, Witnesses F E w := by
  constructor
  · intro covers
    by_cases sat : ∃ g, projects E g
    · obtain ⟨g,x,ok⟩ := sat
      obtain ⟨_,f⟩ := covers g ⟨x,ok⟩
      obtain ⟨m,e⟩ := mgu_of_holds ok
      obtain ⟨v,h⟩ := mgu_of_holds f
      rw [projects_mgu e,projects_mgu h] at covers
      obtain ⟨σ,eq⟩ := (match_iff A _ _).mp covers
      exact ⟨_,realized e h eq⟩
    · exact ⟨fun _ => lift A.base,fun g x h => (sat ⟨g,x,h⟩).elim⟩
  · rintro ⟨w,h⟩ g ⟨x,ok⟩
    exact ⟨_,h g x ok⟩

end JCA.Maximal

import JCA.FixedSamples.Columns

namespace JCA.FixedSamples
open Pattern Constants Colouring

variable {S X : Type} {rank : S → Nat} {m : Nat}

def Generated (only : ∀ s, rank s = 0) (c : X → Column S m) : Relation rank X :=
  fun g => ∃ f, Fixes f ∧ g = generate only c f

variable [DecidableEq S] (only : ∀ s, rank s = 0)

def flat (v : Column S m) : Bool :=
  (indices m).all (fun j => decide (high j v = low v))

theorem flat_iff (v : Column S m) : flat v ↔ v = diagonal (low v) := by
  simp only [flat,List.all_eq_true,mem_indices,forall_const,decide_eq_true_eq]
  constructor
  · intro h
    exact Prod.ext rfl (funext h)
  · intro h i
    exact congrArg (high i) h

@[simp] theorem flat_diagonal (s : S) : flat (diagonal (m := m) s) := (flat_iff _).mpr rfl

def body (v : Column S m) : Pattern rank (Column S m) :=
  if flat v then lift (atom (low v) (only _)) else hole v

/-- The tuple keeps each constant column fixed. Distinct nonconstant
    columns receive independent parameters. -/
theorem body_exact (c : X → Column S m) : inst (body only ∘ c) = Generated only c := by
  funext g
  apply propext
  constructor
  · rintro ⟨ρ,h⟩
    refine ⟨fun v => label ((body only v).eval ρ),?_,?_⟩
    · intro s
      simp only [body,flat_diagonal,if_true,eval_lift,label_atom]
      rfl
    · funext i
      rw [h]
      exact (reify only _).symm
  · rintro ⟨f,fixed,rfl⟩
    refine ⟨fun v => atom (f v) (only _),?_⟩
    intro i
    simp only [Function.comp_def,body]
    split
    · rename_i h
      have eq : f (c i) = low (c i) :=
        (congrArg f ((flat_iff _).mp h)).trans (fixed _)
      rw [generate,eval_lift]
      exact congrArg (fun s => atom s (only s)) eq
    · rfl

def answer (xs : List X) (c : X → Column S m) : Constraint rank (X ⊕ Column S m) :=
  graph xs (body only ∘ c)

theorem answer_exact {xs : List X} (cover : ∀ i, i ∈ xs) (c : X → Column S m) :
    projects (answer only xs c) = Generated only c :=
  (graph_presents cover (body only ∘ c)).eq.trans (body_exact only c)

omit [DecidableEq S] in
/-- The least relation presented by equations that contains all the
    chosen tuples, with arbitrary existential projections allowed. -/
theorem least {x : X → Tree rank} {ys : Fin m → X → Tree rank}
    {B : Type} {E : Constraint rank (X ⊕ B)}
    (active : projects E x) (samples : ∀ i, projects E (ys i)) :
    ∀ g, Generated only (collect x ys) g → projects E g := by
  rintro _ ⟨_,f,rfl⟩
  exact map_projects only active samples f

end JCA.FixedSamples

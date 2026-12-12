import JCA.Unification

namespace JCA
open Pattern

variable {S X H B I : Type} {rank : S → Nat}

abbrev Relation (rank : S → Nat) (X : Type) := (X → Tree rank) → Prop

/-- Existential projection of the extra variables of an equation system. -/
def projects (E : Constraint rank (X ⊕ B)) : Relation rank X :=
  fun g => ∃ b : B → Tree rank, Holds E (Sum.elim g b)

def inst (P : X → Pattern rank H) : Relation rank X :=
  fun g => ∃ θ, ∀ x, g x = eval θ (P x)

def Presents (E : Constraint rank (X ⊕ B)) (P : X → Pattern rank H) :=
  ∀ g, projects E g ↔ inst P g

/-- One direction of FSCD lem:pattern. The residual variables in the
    input signature are used as parameters, including the invisible ones. -/
theorem presents_of_sat {E : Constraint rank (X ⊕ B)} {g} (sat : projects E g) :
    ∃ P : X → Pattern rank (X ⊕ B), Presents E P := by
  obtain ⟨b,h⟩ := sat
  obtain ⟨μ,mgu⟩ := mgu_of_holds h
  refine ⟨fun x => μ (.inl x), ?_⟩
  intro t
  constructor
  · rintro ⟨b,h⟩
    obtain ⟨θ,eq⟩ := (mgu.instances _).mp h
    exact ⟨θ,fun x => eq (.inl x)⟩
  · rintro ⟨θ,eq⟩
    refine ⟨fun y => (μ (.inr y)).eval θ, (mgu.instances _).mpr ⟨θ,?_⟩⟩
    rintro (x|y)
    · exact eq x
    · rfl

def equations (xs : List X) (t : X → Pattern rank (X ⊕ B)) : Constraint rank (X ⊕ B) :=
  xs.map fun x => ⟨.hole (.inl x), t x⟩

theorem holds_equations {xs : List X} (cover : ∀ x, x ∈ xs)
    (t : X → Pattern rank (X ⊕ B)) (g : X → Tree rank) (b : B → Tree rank) :
    Holds (equations xs t) (Sum.elim g b) ↔ ∀ x, g x = eval (Sum.elim g b) (t x) := by
  simp [equations, Holds, eval, cover]

def graph (xs : List X) (P : X → Pattern rank H) :=
  equations xs (fun x => (P x).sub (fun h => hole (.inr h)))

theorem graph_presents {xs : List X} (cover : ∀ x, x ∈ xs) (P : X → Pattern rank H) :
    Presents (graph xs P) P := by
  intro g
  simp only [graph, projects, holds_equations cover, eval_sub, eval, Sum.elim_inr, inst]

/-- Semantics of a family of implications on the observable coordinates.
    The existential quantifier is inside the quantifier over rows. -/
def Answers (D C : I → Constraint rank X) (R : Relation rank X) :=
  ∀ i, (∃ g, R g ∧ Holds (D i) g) ∧ (∀ g, R g → Holds (D i) g → Holds (C i) g)

def HasAnswer (D C : I → Constraint rank X) :=
  ∃ (B : Type) (E : Constraint rank (X ⊕ B)), Answers D C (projects E)

def Checks (D C : Constraint rank X) (P : X → Pattern rank H) :=
  ∃ μ, MGU (D.map (Eqn.map P)) μ ∧ Unifies (C.map (Eqn.map P)) μ

theorem checks_iff (A : Alphabet rank) (D C : Constraint rank X)
    (P : X → Pattern rank H) :
    Checks D C P ↔
      (∃ g, inst P g ∧ Holds D g) ∧ (∀ g, inst P g → Holds D g → Holds C g) := by
  rw [Checks, ← check_iff A]
  simp only [holds_map]
  constructor
  · rintro ⟨⟨θ,h⟩,all⟩
    refine ⟨⟨_,⟨θ,fun _ => rfl⟩,h⟩,?_⟩
    rintro g ⟨ρ,eq⟩
    rw [funext eq]
    exact all ρ
  · rintro ⟨⟨g,⟨θ,eq⟩,h⟩,all⟩
    rw [funext eq] at h
    exact ⟨⟨θ,h⟩,fun ρ => all _ ⟨ρ,fun _ => rfl⟩⟩

theorem Presents.eq {E : Constraint rank (X ⊕ B)} {P : X → Pattern rank H}
    (h : Presents E P) : projects E = inst P := funext (fun g => propext (h g))

theorem answers_are_patterns (i₀ : I) {xs : List X} (cover : ∀ x, x ∈ xs)
    (D C : I → Constraint rank X) :
    HasAnswer D C ↔ ∃ (H : Type) (P : X → Pattern rank H), Answers D C (inst P) := by
  constructor
  · rintro ⟨B,E,h⟩
    obtain ⟨_,sat,_⟩ := (h i₀).1
    obtain ⟨P,pres⟩ := presents_of_sat sat
    rw [pres.eq] at h
    exact ⟨_,P,h⟩
  · rintro ⟨H,P,h⟩
    refine ⟨H, graph xs P, ?_⟩
    rwa [(graph_presents cover P).eq]

theorem answer_test (A : Alphabet rank) (i₀ : I) {xs : List X} (cover : ∀ x, x ∈ xs)
    (D C : I → Constraint rank X) :
    HasAnswer D C ↔ ∃ (H : Type) (P : X → Pattern rank H), ∀ i, Checks (D i) (C i) P := by
  rw [answers_are_patterns i₀ cover]
  simp only [checks_iff A, Answers]

end JCA

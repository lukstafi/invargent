import JCA.Certificate.Written

namespace JCA
open Pattern
variable {S I : Type} {rank : S → Nat} {n : Nat}
    (U : Fin n → Prop) (D C : I → Constraint rank (Fin n))

/-- In the common-witness variant a single assignment to the observable
    coordinates has to satisfy every premise. Relevance stays separate. -/
def Common :=
  ∃ (B : Type) (E : Constraint rank (Fin n ⊕ B)),
    Valid U E ∧ (∃ g, projects E g ∧ ∀ i, Holds (D i) g) ∧
    ∀ i g, projects E g → Holds (D i) g → Holds (C i) g

def InputOnly (E : Constraint rank (Fin n)) :=
  ∀ e ∈ E, ∀ x, occurs x e.lhs ∨ occurs x e.rhs → U x

theorem input_substitution {U : Fin n → Prop} {E : Constraint rank (Fin n)}
    (inputs : InputOnly U E) {g t : Fin n → Tree rank} (agree : ∀ j, U j → g j = t j)
    (old : Holds E g) : Holds E t := by
  intro e mem
  rw [← congr_eval (θ := g) e.lhs (fun j h => agree j (inputs e mem j (.inl h))),
    ← congr_eval (θ := g) e.rhs (fun j h => agree j (inputs e mem j (.inr h)))]
  exact old e mem

theorem Common.ordinary {U : Fin n → Prop} {D C : I → Constraint rank (Fin n)}
    (h : Common U D C) : HasPrefixAnswer U D C := by
  obtain ⟨B,E,ok,⟨g,inst,w⟩,rel⟩ := h
  exact ⟨B,E,ok,fun i => ⟨⟨g,inst,w i⟩,rel i⟩⟩

/-- Jointly satisfiable input-only premises already have a common
    witness under any valid answer, even for an interleaved prefix. -/
theorem compatible (base : Tree rank) (inputs : ∀ i, InputOnly U (D i))
    (together : ∃ g, ∀ i, Holds (D i) g) :
    HasPrefixAnswer U D C ↔ Common U D C := by
  refine ⟨?_, Common.ordinary⟩
  rintro ⟨B,E,ok,answers⟩
  obtain ⟨g,w⟩ := together
  obtain ⟨play,legal,win⟩ := ok (fun _ => base)
  refine ⟨B,E,ok,⟨play g,⟨_,win g⟩,?_⟩,fun i => (answers i).2⟩
  exact fun i => input_substitution (inputs i) (fun j hj => (legal.1 g j hj).symm) (w i)

namespace Certificate

structure Joint (B : Bodies rank n) (η : Inputs rank n) : Prop where
  scope : Strategy U B
  each : ∀ i, Good U (D i) (C i) B η

theorem joint_iff (A : Alphabet rank) :
    Common U D C ↔ ∃ B η, Joint U D C B η := by
  constructor
  · rintro ⟨Z,E,valid,⟨g,mem,w⟩,rel⟩
    obtain ⟨P,pres⟩ := presents_of_sat mem
    have test := presentation_criterion U P A
    have fresh := test.2.mp (test.1.mp ⟨_,_,pres,valid⟩)
    obtain ⟨ρ,eq⟩ := (pres g).mp mem
    have scope := strategy_scope U P ρ fresh
    let B := strategyAt U P ρ
    obtain ⟨η,evals⟩ := strategy_keeps U P ρ eq
    refine ⟨B,η,scope,fun i => ⟨scope,?_,?_⟩⟩
    · rw [holds_map,← funext evals]
      exact w i
    · intro θ
      rw [holds_map,holds_map]
      exact rel i _ ((pres _).mpr (strategy_subset U P ρ ⟨θ,fun _ => rfl⟩))
  · rintro ⟨B,η,ok⟩
    refine ⟨_,_,presentation_valid U B ok.scope.fresh,?_,?_⟩
    · rw [(presentation_exact U B).eq]
      exact ⟨_,⟨η,fun _ => rfl⟩,fun i => (holds_map _ B η).mp (ok.each i).active⟩
    · rw [(presentation_exact U B).eq]
      rintro i g ⟨θ,eq⟩ h
      rw [funext eq] at h ⊢
      exact (holds_map _ B θ).mp ((ok.each i).relevance θ ((holds_map _ B θ).mpr h))

end Certificate
end JCA

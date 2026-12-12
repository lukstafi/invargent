import JCA.Branching.Slots

namespace JCA.Branching.Padding
open Pattern Binary.Signature

variable {S V I X : Type} {r : S → Nat} (P : Padding r)

/-- Every premise match after projection can be lifted to a match before
    projection with the same parameter values after projection. -/
def Lifts (D : Constraint arity V) (p : V → Pattern r X) :=
  ∀ θ : X → T, Holds D (fun v => (P.unpad.term (p v)).eval θ) →
    ∃ ρ : X → Tree r, Holds (P.pad.translate D) (fun v => (p v).eval ρ) ∧
      ∀ x, P.unpad.tree (ρ x) = θ x

theorem reflect {p : V → Pattern r X} {D C : I → Constraint arity V}
    (h : Answers (P.rows D) (P.rows C) (inst p)) (lift : ∀ i, P.Lifts (D i) p) :
    Answers D C (inst fun v => P.unpad.term (p v)) := by
  intro i
  constructor
  · obtain ⟨g,⟨ω,eq⟩,pre⟩ := (h i).1
    rw [funext eq] at pre
    exact ⟨_,⟨fun x => P.unpad.tree (ω x),fun v => (P.unpad.eval_term (p v) ω).symm⟩,
      P.project pre⟩
  · rintro g ⟨θ,eq⟩ pre
    rw [funext eq] at pre ⊢
    obtain ⟨ρ,next,fixed⟩ := lift i θ pre
    have post := P.project (D := C i) ((h i).2 _ ⟨ρ,fun _ => rfl⟩ next)
    simpa only [← P.unpad.eval_term,funext fixed] using post

variable {n : Nat} {U : Fin n → Prop} {D C : I → Constraint arity (Fin n)}

theorem prefix_reflect (lift : ∀ {X : Type} (p : Fin n → Pattern r X), Fresh U p →
    ∀ i, (∃ ω, Holds (P.rows D i) (fun v => (p v).eval ω)) → P.Lifts (D i) p) :
    HasPrefixAnswer U (P.rows D) (P.rows C) ↔ HasPrefixAnswer U D C := by
  refine ⟨?_,P.prefix_forward⟩
  intro h
  obtain ⟨X,p,fresh,ok⟩ := (prefix_patterns U P.alphabet _ _).mp h
  refine (prefix_patterns U source _ _).mpr
    ⟨X,_,P.unpad.scope fresh,P.reflect ok (fun i => lift p fresh i ?_)⟩
  obtain ⟨g,⟨ω,eq⟩,pre⟩ := (ok i).1
  exact ⟨ω,by rwa [← funext eq]⟩

def InputsOnly (U : Fin n → Prop) (D : Constraint arity (Fin n)) :=
  ∀ e ∈ D, ∀ i, occurs i e.lhs ∨ occurs i e.rhs → U i

/-- No equations among the input variables need to be solved again.
    Lift all parameter values by padding, which agrees with padding the
    corresponding input values since their patterns are bare parameters. -/
theorem input_lifts {D : Constraint arity (Fin n)} (only : InputsOnly U D)
    {p : Fin n → Pattern r X} (fresh : Fresh U p) : P.Lifts D p := by
  intro θ sat
  let ρ := fun x => P.pad.tree (θ x)
  let g := fun i => (P.unpad.term (p i)).eval θ
  have next := P.pad.holds sat
  refine ⟨ρ,?_,fun x => P.roundtrip_tree _⟩
  intro e mem
  obtain ⟨e,me,rfl⟩ := List.mem_map.mp mem
  have eq (i : Fin n) (hi : U i) : (p i).eval ρ = P.pad.tree (g i) := by
    obtain ⟨x,ev,_⟩ := fresh i hi
    unfold g; rw [ev]; rfl
  have lhs : eval (fun i => (p i).eval ρ) (P.pad.term e.lhs) =
      eval (fun i => P.pad.tree (g i)) (P.pad.term e.lhs) :=
    congr_eval _ fun i occ => eq i (only e me _ (.inl (P.pad.occurs_of_term occ)))
  have rhs : eval (fun i => (p i).eval ρ) (P.pad.term e.rhs) =
      eval (fun i => P.pad.tree (g i)) (P.pad.term e.rhs) :=
    congr_eval _ fun i occ => eq i (only e me _ (.inr (P.pad.occurs_of_term occ)))
  exact lhs.trans ((next _ (List.mem_map.mpr ⟨e,me,rfl⟩)).trans rhs.symm)

theorem input_iff (only : ∀ i, InputsOnly U (D i)) :
    HasPrefixAnswer U (P.rows D) (P.rows C) ↔ HasPrefixAnswer U D C :=
  P.prefix_reflect fun _ fresh i _ => P.input_lifts (only i) fresh

end JCA.Branching.Padding

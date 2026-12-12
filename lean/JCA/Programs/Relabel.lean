import JCA.Programs.Scheme
import JCA.Branching.Bundle

namespace JCA.Programs.Fixed
open Pattern Branching

variable {S T X Y H : Type} {r : S → Nat} {k : T → Nat}

def relabel (f : X → Y) (D : Bool → Constraint r X) (i : Bool) :=
  (D i).map (Eqn.map fun x => hole (f x))

theorem holds_relabel (F : Frames r k) (f : X → Y) (D : Bool → Constraint r X)
    (i : Bool) (g : Y → Tree k) :
    Holds (F.translate (relabel f D i)) g ↔ Holds (F.translate (D i)) (fun x => g (f x)) := by
  rw [relabel,← F.map_translate,holds_map]
  rfl

/-- Changes in the left goals change the type indexing the slots.
    Relabelling brings them all back to one fixed set of variables. -/
theorem relabel_iff (f : X → Y) (b : Y → X) (left : ∀ x, b (f x) = x)
    (xs : Binary.Cover X) (ys : Binary.Cover Y) (D C : Bool → Constraint r X) :
    HasAnswer (relabel f D) (relabel f C) ↔ HasAnswer D C := by
  rw [answers_are_patterns false ys.complete,answers_are_patterns false xs.complete]
  have lift (H : Type) (Q : Y → Pattern r H) :
      Answers (relabel f D) (relabel f C) (inst Q) ↔
        Answers D C (inst fun x => Q (f x)) := by
    simp only [Answers,relabel,holds_map,eval]
    constructor
    · intro a i
      constructor
      · obtain ⟨g,⟨ρ,e⟩,pre⟩ := (a i).1
        exact ⟨_,⟨ρ,fun x => e (f x)⟩,pre⟩
      · rintro g ⟨ρ,e⟩ pre
        rw [funext e] at pre ⊢
        exact (a i).2 _ ⟨ρ,fun _ => rfl⟩ pre
    · intro a i
      constructor
      · obtain ⟨g,⟨ρ,e⟩,pre⟩ := (a i).1
        rw [funext e] at pre
        exact ⟨_,⟨ρ,fun _ => rfl⟩,pre⟩
      · rintro g ⟨ρ,e⟩ pre
        exact (a i).2 _ ⟨ρ,fun x => e (f x)⟩ pre
  constructor
  · rintro ⟨_,Q,h⟩
    exact ⟨_,_,(lift _ Q).mp h⟩
  · rintro ⟨_,Q,h⟩
    refine ⟨_,fun y => Q (b y),(lift _ _).mpr ?_⟩
    simpa only [left] using h

end JCA.Programs.Fixed

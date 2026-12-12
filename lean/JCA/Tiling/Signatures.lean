import JCA.Tiling.Shallow
import JCA.Branching.Padding

namespace JCA.Tiling
open Branching Binary.Signature

variable {S V I X : Type} {r : S → Nat} {d : Nat} (P : Padding r)

theorem roundtrip_tree (t : T) : P.unpad.tree (P.pad.tree t) = t := by
  let f : Empty → T := Empty.elim
  have one := P.pad.eval_term (Pattern.lift (X := Empty) t) f
  have two := P.unpad.eval_term (P.pad.term (Pattern.lift (X := Empty) t))
    (fun x => P.pad.tree (f x))
  rw [P.roundtrip,Pattern.eval_lift,one,Pattern.eval_lift] at two
  exact two.symm

theorem project_inst {p : V → Pattern r X} {g : V → Tree r} (h : inst p g) :
    inst (fun i => P.unpad.term (p i)) (fun i => P.unpad.tree (g i)) := by
  obtain ⟨f,e⟩ := h
  exact ⟨fun x => P.unpad.tree (f x),fun i => by simp only [P.unpad.eval_term,e]⟩

theorem pullback {U : Fin d → Prop} {D C : I → Constraint arity (Fin d)}
    (inputs : ∀ row, InputsOnly U (D row))
    {p : Fin d → Pattern r X} (fresh : Fresh U p)
    (ok : Answers (P.rows D) (P.rows C) (inst p)) :
    Answers D C (inst fun i => P.unpad.term (p i)) := by
  intro row
  constructor
  · obtain ⟨g,h,sat⟩ := (ok row).1
    exact ⟨_,project_inst P h,by simpa only [Padding.rows,P.roundtrip_D] using P.unpad.holds sat⟩
  · rintro g ⟨f,h⟩ pre
    let v := fun i => (p i).eval (fun x => P.pad.tree (f x))
    have project : (fun i => P.unpad.tree (v i)) = g := by
      funext i
      rw [h]
      unfold v
      rw [← P.unpad.eval_term]
      simp only [roundtrip_tree]
    have agree (i) (hi : U i) : v i = P.pad.tree (g i) := by
      obtain ⟨x,eq,_⟩ := fresh i hi
      unfold v
      simp only [h,eq]
      rfl
    have lifted : Holds (P.rows D row) v := by
      intro e mem
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
      have left : (P.pad.term a.lhs).eval v =
          (P.pad.term a.lhs).eval (fun i => P.pad.tree (g i)) :=
        Pattern.congr_eval _ (fun i occ => agree i (inputs row _ ha i (.inl (P.pad.occurs_of_term occ))))
      have right : (P.pad.term a.rhs).eval v =
          (P.pad.term a.rhs).eval (fun i => P.pad.tree (g i)) :=
        Pattern.congr_eval _ (fun i occ => agree i (inputs row _ ha i (.inr (P.pad.occurs_of_term occ))))
      exact left.trans ((P.pad.holds pre _ (List.mem_map.mpr ⟨a,ha,rfl⟩)).trans right.symm)
    have answer := (ok row).2 v ⟨_,fun _ => rfl⟩ lifted
    simpa only [Padding.rows,P.roundtrip_D,project] using P.unpad.holds answer

/-- Additional children of the branching symbol can be erased here.
    At a universal coordinate the answer is a bare parameter, so the
    lifted assignment still satisfies every input-only premise. -/
theorem branching_iff {U : Fin d → Prop} {D C : I → Constraint arity (Fin d)}
    (inputs : ∀ row, InputsOnly U (D row)) :
    HasPrefixAnswer U (P.rows D) (P.rows C) ↔ HasPrefixAnswer U D C := by
  refine ⟨?_,P.prefix_forward⟩
  intro h
  obtain ⟨X,p,fresh,ok⟩ := (prefix_patterns _ P.alphabet _ _).mp h
  exact (prefix_patterns _ Tiling.alphabet _ _).mpr
    ⟨X,_,P.unpad.scope fresh,pullback P inputs fresh ok⟩

/-- Each argument of a padded pair is a variable or the distinguished
    nullary symbol. -/
inductive Padded (P : Padding r) : Pattern r V → Prop where
  | var (x) : Padded P (.hole x)
  | pair (x y : V) : Padded P (P.pair (.hole x) (.hole y))

theorem padded {p : Pattern arity V} (flat : Flat p) : Padded P (P.pad.term p) := by
  cases flat with
  | var => exact .var _
  | node xs =>
    rw [Frames.term]
    exact show Padded P ((P.pair _ _).sub _) from by
      rw [Padding.sub_pair];exact .pair (xs ⟨0,by decide⟩) (xs ⟨1,by decide⟩)

theorem padded_rows {Q : Constraint arity V} (q : Shallow Q) :
    ∀ e ∈ P.pad.translate Q, Padded P e.lhs ∧ Padded P e.rhs := by
  intro e h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  exact ⟨padded P (q a ha).1,padded P (q a ha).2⟩

namespace Torus
variable {n m : Nat} {B : Type} {D : Domino B m} (J : (net n D).Index (Fact n D))

theorem branching :
    HasPrefixAnswer J.U (P.rows J.D) (P.rows J.C) ↔ ∃ G, D.Tiled n G :=
  (branching_iff P (C := J.C) (fun row => (J.shallow_D row).2)).trans (prefix_iff J)

theorem branching_data :
    (∃ g, ∀ row, Holds (P.rows J.D row) g) ∧
    ∀ row, (∀ e ∈ P.rows J.D row, Padded P e.lhs ∧ Padded P e.rhs ∧
      ∀ x, Pattern.occurs x e.lhs ∨ Pattern.occurs x e.rhs → J.U x) ∧
    ∀ e ∈ P.rows J.C row, Padded P e.lhs ∧ Padded P e.rhs := by
  obtain ⟨g,h⟩ := J.common_input (ranks n D)
  refine ⟨⟨fun i => P.pad.tree (g i),fun row => P.pad.holds (h row)⟩,?_⟩
  intro row
  refine ⟨?_,padded_rows P (shallow_C J row)⟩
  intro e mem
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
  have flat := (J.shallow_D row).1 a ha
  exact ⟨padded P flat.1,padded P flat.2,fun x h => (J.shallow_D row).2 a ha x
    (Or.imp (fun l => P.pad.occurs_of_term l) (fun r => P.pad.occurs_of_term r) h)⟩

end Torus
end JCA.Tiling

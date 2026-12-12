import JCA.LocalSlots.Conservativity

namespace JCA.LocalSlots.Old
open Programs Pattern Branching

variable {S T X H B G : Type} {r : S → Nat} {k : T → Nat}

theorem only_tree (sub : ∀ s t : S, s = t) (a b : Tree r) : a = b := by
  obtain ⟨z,h⟩ := leaf a
  rcases a with ⟨s,f⟩
  rcases b with ⟨t,g⟩
  cases sub s t
  have zero : r s = 0 := by rw [sub s z,h]
  exact congrArg _ (funext fun j => Fin.elim0 (Fin.cast zero j))

variable (xs : Roster X) (D C : Bool → Constraint r X)

include xs in
theorem old_singleton (sub : ∀ s t : S, s = t) (a : Tree r) : HasAnswer D C := by
  rw [answers_are_patterns false xs.complete]
  exact ⟨Unit,fun _ => Pattern.lift a,fun _ =>
    ⟨⟨_,⟨fun _ => a,fun _ => rfl⟩,fun _ _ => only_tree sub _ _⟩,
      fun _ _ _ _ _ => only_tree sub _ _⟩⟩

theorem embedded_singleton (P : Program r X) (sub : ∀ s t : S, s = t) (a : Tree r) :
    HasAnswer (P.embed D) (P.embed C) := by
  rw [answers_are_patterns false P.xs.complete]
  let q : X → P.Term Unit := fun _ => Pattern.lift (P.extend.tree a)
  refine ⟨Unit,q,fun i => ⟨⟨_,⟨fun _ => P.R,fun x => eval_lift _ _ |>.symm⟩,?_⟩,?_⟩⟩
  · exact P.extend.holds (θ := fun _ => a) (D := D i) (fun _ _ => only_tree sub _ _)
  · rintro _ ⟨θ,e⟩ _
    simp only [funext e,q,eval_lift]
    exact P.extend.holds (θ := fun _ => a) (D := C i) (fun _ _ => only_tree sub _ _)

variable {D C} {P : Program r X} (syms : Roster S) (decl : Compiles P D C)
include syms decl

/-- One ground tree suffices for the existence comparison. In the
    singleton case, assign that tree at every old variable in both
    signatures. The argument does not transfer individual schemes. -/
theorem inhabited_extension (a : Tree r) (sep : Restricted.NoCross P) :
    HasAnswer (P.embed D) (P.embed C) ↔ HasAnswer D C := by
  by_cases sub : ∀ s t : S, s = t
  · exact iff_of_true (embedded_singleton D C P sub a) (old_singleton P.xs D C sub a)
  obtain ⟨s,h⟩ := Classical.not_forall.mp sub
  obtain ⟨t,ne⟩ := Classical.not_forall.mp h
  exact extension ⟨a,s,t,ne⟩ syms decl sep

theorem inhabited_translation (a : Tree r) (sep : Restricted.NoCross P) :
    HasPrefixAnswer P.univ P.premise P.conclusion ↔ HasAnswer D C :=
  decl.raw_equations.trans (inhabited_extension syms decl a sep)

end JCA.LocalSlots.Old

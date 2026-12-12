import JCA.LocalSlots.NoExtension

namespace JCA.LocalSlots.Old
open Programs Pattern Branching

variable {S T X H B G : Type} {r : S → Nat} {k : T → Nat}

variable (P : Program r X) (A : Alphabet r)

theorem project (a : Tree r) {D : Constraint r X} (g : P.Indices)
    (h : Holds (P.extend.translate D) g) : Holds D (fun x => (erase P a).tree (g x)) := by
  intro e m
  have eq := h _ (List.mem_map.mpr ⟨e,m,rfl⟩)
  rw [← evaluate,← evaluate]
  exact congrArg _ eq

variable {D C : Bool → Constraint r X}

include A in
theorem patterns (q : X → Pattern r H) :
    Answers D C (inst q) ↔ Answers (P.embed D) (P.embed C) (inst (extend P q)) := by
  refine ⟨P.extend.patterns A P.keeps,?_⟩
  intro ok i
  constructor
  · obtain ⟨g,⟨θ,e⟩,pre⟩ := (ok i).1
    refine ⟨_,⟨fun y => (erase P A.base).tree (θ y),?_⟩,project P A.base g pre⟩
    intro x
    rw [e,extend,evaluate]
  · rintro g ⟨θ,e⟩ pre
    have lifted : inst (extend P q) (fun x => P.extend.tree (g x)) := by
      refine ⟨fun y => P.extend.tree (θ y),fun x => ?_⟩
      dsimp only
      rw [e,extend,Frames.eval_term]
    have old := project P A.base _ ((ok i).2 _ lifted (P.extend.holds pre))
    simpa only [right_inverse] using old

variable {P} (syms : Roster S) (decl : Compiles P D C)

include A syms decl

/-- A domain tuple written in the original alphabet answers the
    original equations exactly when its embedding gives a live type. -/
theorem scheme (q : X → Pattern r H) (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    Answers D C (inst q) ↔ Core.LiveType P syms Γ inv (P.tag (extend P q)) P.result := by
  rw [Core.exact_type syms decl,patterns P A]
  simp

/-- Under separation, even an answer originally using the arrow can
    be replaced by an answer over the original alphabet. -/
theorem translation (sep : Restricted.NoCross P) :
    HasPrefixAnswer P.univ P.premise P.conclusion ↔ HasAnswer D C := by
  rw [← raw P A syms sep,answers_are_patterns false P.xs.complete]
  apply exists_congr
  intro Z
  apply exists_congr
  intro q
  rw [old_iff P A,Restricted.accepts_iff P syms (fun _ _ => False) (fun _ => True),
    scheme A syms decl _ (fun _ _ => False) (fun _ => True)]

/-- Adding the new symbols and the arrow conservatively extends
    this instance, even when the original alphabet is monadic. -/
theorem extension (sep : Restricted.NoCross P) :
    HasAnswer (P.embed D) (P.embed C) ↔ HasAnswer D C :=
  decl.raw_equations.symm.trans (translation A syms decl sep)

end JCA.LocalSlots.Old

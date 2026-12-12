import JCA.Repeated.Universal

namespace JCA.Repeated
open Binary History

namespace Indexed
variable {A B U X : Type} [DecidableEq A] [DecidableEq B] [DecidableEq U]
  (D : Diagram A B U) (as : Cover A) (bs : Cover B) (us : Cover U)
  (input : X → T B)

def Source (accepts : X → Prop) :=
  ∃ G : Type, ∃ L : Layout (G ⊕ Unit), ∃ k, ∃ R : Rules L k,
    ∃ s : X → Binary.Source L (Fin 6), ∃ t : Binary.Source L (Fin 6),
      ∀ x, (∃ d, R.Steps (fill d (s x)) (fill d t)) ↔ accepts x

include as bs us in
theorem directed (base : A) (accepts : X → Prop)
    (h : ∀ x, D.Shift (input x) ↔ accepts x) : Source accepts := by
  refine ⟨_,_,_,D.system as bs us,fun x => Diagram.first (input x),D.second,?_⟩
  intro x
  exact (Iff.symm (exists_congr (fun _ => Rules.reach_iff))).trans
    ((D.source as bs us base _).trans (h x))

end Indexed

namespace Universal
open Stacks

/-- One fixed ground rewrite table for the entire CM2 problem. This
    gives the source independently of its later use in the two calls. -/
theorem source : Indexed.Source accepts :=
  Indexed.directed Interpreter.E.diagram
    (glyphs Interpreter.controls Interpreter.symbols)
    (letters Interpreter.controls Interpreter.symbols)
    (states Interpreter.controls Interpreter.symbols)
    start .last accepts (fun x => Interpreter.fixed_shift x.1 x.2)

end Universal
end JCA.Repeated

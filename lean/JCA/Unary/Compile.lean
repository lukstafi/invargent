import JCA.Unary.Equivalence
import JCA.Unary.Numbering

namespace JCA.Unary.CNF
open JCA.Words
variable {A X : Type} [Subsingleton A] [DecidableEq X]

local instance letters : DecidableEq A := fun a b => .isTrue (Subsingleton.elim a b)

/-- 3-CNF with natural-number variables. Each identifier is a position
    in the list of literals. -/
def compile (s : System A X) : ThreeSAT.Formula Nat := numbered (generate s)

theorem compile_iff (s : System A X) : ThreeSAT.Sat (compile s) ↔ Unary.Sat s :=
  (numbered_iff _).trans (generate_iff s)

theorem compile_size (s : System A X) :
    (compile s).length = clauseCount (symbols s).length s.length :=
  by rw [compile,numbered,List.length_map,generate_size]

theorem compile_bound (s : System A X) :
    Within (3 * clauseCount (symbols s).length s.length) (compile s) := by
  rw [← generate_size s]
  exact numbered_bound _

/-- Translate a model supplied by a 3-SAT solver. -/
def extract (s : System A X) (v : Nat → Bool) : X → List A :=
  instantiate s (recover (width (symbols s).length) (restore (generate s) v))

theorem extract_solves {s : System A X} {v : Nat → Bool} (h : Models v (compile s)) :
    Solves s (extract s v) := generate_sound (restore_model h)

/-- Translate a small solution to a model with the same numeric identifiers. -/
def assignment (s : System A X) (l : X → Nat) : Nat → Bool :=
  numberModel (generate s) (model l)

theorem assignment_works {s : System A X} {l : X → Nat} (h : Balanced s l)
    (fits : ∀ x, l x < 2 ^ (symbols s).length) :
    Models (assignment s l) (compile s) := number_model (model_correct h fits)

end JCA.Unary.CNF

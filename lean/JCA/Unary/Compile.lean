import JCA.Unary.Equivalence
import JCA.Unary.Index

namespace JCA.Unary.CNF
open JCA.Words
variable {A X : Type} [Subsingleton A] [DecidableEq X]

local instance letters : DecidableEq A := fun a b => .isTrue (Subsingleton.elim a b)

/-- 3-CNF with natural-number variables. Each identifier is a position
    in the list of literals. -/
def compile (s : System A X) : ThreeSAT.Formula Nat := numbered (generate s)

/-- Hash the wire kind, position and suffix length. Equality still
    checks the full names, so unknowns need no hashing instance. -/
def hashWire {A X : Type} : Wire A X → UInt64
  | .fixed b => hash b
  | .input _ i => mixHash 1 (hash i)
  | .out _ t i => mixHash 2 (hash (t.length,i))
  | .carry _ t i => mixHash 3 (hash (t.length,i))
  | .prop _ t i => mixHash 4 (hash (t.length,i))
  | .gen _ t i => mixHash 5 (hash (t.length,i))
  | .relay _ t i => mixHash 6 (hash (t.length,i))

local instance hashed : Hashable (Wire A X) := ⟨hashWire⟩

def compileFast (s : System A X) := fastNumbered (generate s)

@[csimp] theorem compile_eq : @compile = @compileFast := by
  funext A X _ _ s
  exact (fast_eq (generate s)).symm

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

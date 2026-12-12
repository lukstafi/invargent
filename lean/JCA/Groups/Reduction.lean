import JCA.Groups.Gates

namespace JCA.Groups
open Words Normalize
variable {S X : Type} {rank : S → Nat} {m : Nat}
    (s : Signature rank) (b : Letter rank)

/-- A plain instance. No designated parameters or prefix. -/
structure Problem (rank : S → Nat) where
  n : Nat
  d : Option Bool → Clause rank n
  c : Option Bool → Clause rank n

def Problem.Yes (p : Problem rank) := HasAnswer p.d p.c

def build (ls : List (Gate (Letter rank) (Fin m))) : Problem rank :=
  ⟨m + ls.length,pre s b (sample s ls.get),post s (low s ls.get)⟩

def compile (es : System (Letter rank) (Fin m)) :=
  build s b (Tandem.program m (emit 0 es))

variable (mono : Monadic.Mono rank) (ne : s.g ≠ b)
include mono ne

/-- Three plain implications suffice to simulate arbitrary word
    equations. Only two of the three conclusions are nonempty. -/
theorem reduction (es : System (Letter rank) (Fin m)) :
    (compile s b es).Yes ↔ Solvable es :=
  (gates s b mono ne _).trans ((LowerRun.feasible_iff (LowerRun.offset_ok es)).trans
    (normalize es))

theorem arbitrary [DecidableEq X] (es : System (Letter rank) X) :
    (compile s b (number es)).Yes ↔ Solvable es :=
  (reduction s b mono ne _).trans (number_iff es)

theorem three_sat [DecidableEq X] (cs : ThreeSAT.Formula X) :
    (compile s b (number (ThreeSAT.encode s.g cs))).Yes ↔ ThreeSAT.Sat cs :=
  (arbitrary s b mono ne _).trans (ThreeSAT.word_reduction _ _)

end JCA.Groups

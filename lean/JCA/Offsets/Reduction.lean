import JCA.Offsets.Gates

namespace JCA.Offsets
open Words Normalize
variable {S X A : Type} {rank : S → Nat} {m : Nat} (s : Signature rank)

structure Problem (rank : S → Nat) where
  n : Nat
  d : Bool → Clause rank n
  c : Bool → Clause rank n

def Problem.Yes (p : Problem rank) := HasAnswer p.d p.c

def buildBy (ls : List (Gate A (Fin m))) (w : Labels (m+ls.length)) : Problem rank :=
  ⟨m + ls.length,preBy s w (sample s ls.get),post s (checks s ls.get)⟩

def build (ls : List (Gate A (Fin m))) : Problem rank :=
  ⟨m + ls.length,pre s (sample s ls.get),post s (checks s ls.get)⟩

def program (m : Nat) (gs : List (Gate A (Fin m ⊕ Nat))) :=
  gs.map (LowerRun.rename (LowerRun.offset m gs.length))

def compile (es : System A (Fin m)) := build s (program m (emit 0 es))

variable (mono : Monadic.Mono rank)
include mono

section
variable [Subsingleton A] (a : A)
include a

theorem reductionBy (es : System A (Fin m))
    {w : Labels (m + (emit 0 es).length + 1 + (program m (emit 0 es)).length)} (fresh : Fresh w) :
    (buildBy s (program m (emit 0 es)) w).Yes ↔ Solvable es :=
  (gatesBy s a mono _ fresh).trans ((LowerRun.feasible_iff (LowerRun.offset_ok es)).trans
    (normalize es))

/-- One-letter word equations need just one ordinary implication and
    a partial example. Extra unary symbols in the target are allowed. -/
theorem reduction (es : System A (Fin m)) :
    (compile s es).Yes ↔ Solvable es :=
  (gates s a mono _).trans ((LowerRun.feasible_iff (LowerRun.offset_ok es)).trans
    (normalize es))

theorem arbitrary [DecidableEq X] (es : System A X) :
    (compile s (number es)).Yes ↔ Solvable es :=
  (reduction s mono a _).trans (number_iff es)

end

theorem three_sat [DecidableEq X] (cs : ThreeSAT.Formula X) :
    (compile s (number (ThreeSAT.encode () cs))).Yes ↔ ThreeSAT.Sat cs :=
  (arbitrary s mono () _).trans (ThreeSAT.word_reduction _ _)

end JCA.Offsets

import JCA.Repeated.Window
import JCA.Repeated.Uniform
import JCA.Repeated.Source

/- Direct fixed templates for an arbitrary finite-state Turing machine.
   The input alphabet can include the blank. -/
namespace JCA.Repeated.TapeMachine
open JCA.Repeated.Stacks
open Binary History Branching

variable {Q A S : Type} [DecidableEq Q] [DecidableEq A] {r : S → Nat}
    (M : Turing.Machine Q A) (qs : Cover Q) (as : Cover A)

def moves := glyphs (alphabet qs) as
def views := JCA.Repeated.Stacks.letters (alphabet qs) as
def checks := states (alphabet qs) as

include qs as in
theorem directed : Indexed.Source M.Halts :=
  Indexed.directed (engine M).diagram (moves qs as) (views qs as) (checks qs as)
    (start M) .last _ (shift M)

variable (P : Padding r)

def quantified :=
  Indexed.build (engine M).diagram (moves qs as) (views qs as) (checks qs as) P (start M)

def plain :=
  Pair.build (engine M).diagram (moves qs as) (views qs as) (checks qs as) .last .last P (start M)

theorem quantified_iff : (quantified M qs as P).Correct M.Halts :=
  Indexed.correct _ _ _ _ _ _ .last _ (shift M)

theorem plain_iff : (plain M qs as P).Correct M.Halts :=
  Pair.correct _ _ _ _ _ _ _ _ _ (shift M)

end JCA.Repeated.TapeMachine

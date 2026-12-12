import JCA.TinyRigid.Reduction
import JCA.TwoVars.Short
import JCA.RigidCode.Halting

namespace JCA.TinyRigid
open Chains
variable {C X I : Type}

open Turing TwoRigid
variable {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : Machine Q A) (qs : Binary.Cover Q) (as : Binary.Cover A)

def P := TwoVars.spec (compile M qs as) goal (states qs as) as

def accept : Raw (TwoVars.Ink (compile M qs as)) (TwoVars.Tag (compile M qs as)) :=
  .leaf (.check false (P M qs as).accept)

def raw (w : List A) : Raw (TwoVars.Ink (compile M qs as)) (TwoVars.Tag (compile M qs as)) :=
  dst false (TwoVars.paint (compile M qs as) 0 (StackLog.record (compile M qs as) (start M w)))

def header := code (P M qs as).symbols (accept M qs as)

def input (w : List A) := code (P M qs as).symbols (raw M qs as w)

def hypotheses := rules (P M qs as).symbols ∘ TwoVars.rules (P M qs as)

/-- Each variable ranges over finite trees with a single constant.
    A machine fixes both hypothesis sets and the header once and
    for all words. -/
theorem halting (w : List A) :
    Query (hypotheses M qs as) (header M qs as) (input M qs as w) ↔ M.Halts w := by
  unfold hypotheses header input
  rw [reduction _ .guard]
  rw [← query_iff (P M qs as).symbols .guard]
  exact TwoVars.Short.halting M qs as w

def question (w : List A) : RigidCode.Instance :=
  system ⟨[()],fun _ => .head _⟩ () (hypotheses M qs as) (header M qs as) (input M qs as w)

theorem system_iff (w : List A) :
    (∃ d, (question M qs as w).Solves d) ↔ M.Halts w :=
  (query_iff ..).trans (halting M qs as w)

theorem form (w : List A) :
    let R := question M qs as w
    R.rules = hypotheses M qs as ∧ (∀ i, R.lhs i = Yv) ∧
    R.rhs false = .fork Xv Xv ∧
    R.rhs true = .fork (TreeTest.literal (header M qs as))
      (.fork (TreeTest.literal (input M qs as w)) Xv) :=
  ⟨rfl,fun _ => rfl,rfl,rfl⟩

end JCA.TinyRigid

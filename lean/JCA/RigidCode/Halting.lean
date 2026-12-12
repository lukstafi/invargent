import JCA.RigidCode.Reduction
import JCA.TwoVars.Halting

namespace JCA.RigidCode
open Chains
variable {C X I : Type}

open Turing Turing.Diagonal

/-- Exactly two equations, exactly two variables, and just one
    binary symbol and one constant. -/
abbrev Instance := System Bool Unit Bool

variable {Q A : Type} [DecidableEq Q] [DecidableEq A] (M : Machine Q A)
    (qs : Binary.Cover Q) (as : Binary.Cover A)

def question (w : List A) : Instance := compile (TwoVars.instanceOf M qs as w)

theorem halting (w : List A) : (∃ d, (question M qs as w).Solves d) ↔ M.Halts w :=
  (reduction _).trans (TwoVars.halting M qs as w)

theorem same (w v : List A) :
    (question M qs as w).rules = (question M qs as v).rules ∧
    (question M qs as w).lhs = (fun _ => .leaf (.inr true)) ∧
    (question M qs as w).rhs false = (question M qs as v).rhs false :=
  ⟨rfl,rfl,rfl⟩

def make (p : Program) : Instance :=
  question p.machine p.statesCover p.alphabet (p.word p.encode)

def Yes (I : Instance) := ∃ d, I.Solves d

theorem self_iff (p : Program) : Yes (make p) ↔ p.Self :=
  halting p.machine p.statesCover p.alphabet _

theorem no_decider : ¬ ∃ d : Decider, d.Decides make Yes :=
  Diagonal.no_decider make Yes self_iff

theorem no_complement : ¬ ∃ r : Program, r.Recognizes make (fun i => ¬ Yes i) :=
  Diagonal.no_complement make Yes self_iff

theorem undecidable : ¬ ∃ d : Decider, d.Solves (Diagonal.question make Yes) :=
  Diagonal.undecidable make Yes self_iff

end JCA.RigidCode

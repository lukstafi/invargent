import JCA.TwoRigid.Reduction
import JCA.Turing.Language
import JCA.Turing.Reduction

namespace JCA.TwoRigid
open Chains
variable {C S : Type}

open Turing Turing.Diagonal

variable {Q A : Type} [DecidableEq A]
    (M : Machine Q A) (qs : Binary.Cover Q) (as : Binary.Cover A)

/-- The system has exactly two goals over constants and one binary
    constructor. No variable occurs in a hypothesis. -/
def instanceOf (w : List A) :=
  Log.system (compile M qs as) (states qs as) as (start M w) goal

theorem halting (w : List A) :
    (∃ d, (instanceOf M qs as w).Solves d) ↔ M.Halts w :=
  (Log.reduction ..).trans (Turing.reduction M qs as w)

theorem fixed (w v : List A) :
    (instanceOf M qs as w).rules = (instanceOf M qs as v).rules ∧
    (instanceOf M qs as w).lhs = (instanceOf M qs as v).lhs ∧
    (instanceOf M qs as w).rhs false = (instanceOf M qs as v).rhs false :=
  ⟨rfl,rfl,rfl⟩

abbrev Instance := Σ K : Type, Chains.System Bool K Name

def make (p : Program) : Instance :=
  ⟨_,instanceOf p.machine p.statesCover p.alphabet (p.word p.encode)⟩

def Yes (I : Instance) := ∃ d, I.2.Solves d

theorem self_iff (p : Program) : Yes (make p) ↔ p.Self :=
  halting p.machine p.statesCover p.alphabet _

theorem no_decider : ¬ ∃ d : Decider, d.Decides make Yes :=
  Diagonal.no_decider make Yes self_iff

theorem no_negative : ¬ ∃ r : Program, r.Recognizes make (fun i => ¬ Yes i) :=
  Diagonal.no_complement make Yes self_iff

end JCA.TwoRigid

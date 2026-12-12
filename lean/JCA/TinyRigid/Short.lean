import JCA.TinyRigid.Machine
import JCA.TwoVars.ShortLean

namespace JCA.TinyRigid
open Chains
variable {C X I : Type}

open Turing Turing.Diagonal TwoRigid
variable {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : Machine Q A) (qs : Binary.Cover Q) (as : Binary.Cover A)

/-- Fewer hypotheses suffice. Only the test aliases on the first
    side and the transitions and output images on the second remain. -/
def reduced := rules (P M qs as).symbols ∘ TwoVars.ShortLean.rules (P M qs as)

theorem short (w : List A) :
    Query (reduced M qs as) (header M qs as) (input M qs as w) ↔ M.Halts w := by
  unfold reduced header input
  rw [reduction _ .guard]
  rw [← query_iff (P M qs as).symbols .guard]
  exact TwoVars.ShortLean.halting M qs as w

def target (w : List A) : RigidCode.Instance :=
  system ⟨[()],fun _ => .head _⟩ () (reduced M qs as) (header M qs as) (input M qs as w)

theorem target_iff (w : List A) :
    (∃ d, (target M qs as w).Solves d) ↔ M.Halts w :=
  (query_iff ..).trans (short M qs as w)

def make (p : Program) : RigidCode.Instance :=
  target p.machine p.statesCover p.alphabet (p.word p.encode)

theorem self_iff (p : Program) : RigidCode.Yes (make p) ↔ p.Self :=
  target_iff p.machine p.statesCover p.alphabet _

theorem no_decider : ¬ ∃ d : Decider, d.Decides make RigidCode.Yes :=
  Diagonal.no_decider make RigidCode.Yes self_iff

theorem no_negative : ¬ ∃ r : Program, r.Recognizes make (fun i => ¬ RigidCode.Yes i) :=
  Diagonal.no_complement make RigidCode.Yes self_iff

end JCA.TinyRigid

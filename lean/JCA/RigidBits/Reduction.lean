import JCA.RigidBits.Codec

namespace JCA.RigidBits
open Turing Turing.Diagonal

def reduce (p : Program) := pack (RigidCode.make p)

theorem reduction (p : Program) : Yes (reduce p) ↔ p.Self :=
  (pack_iff _).trans (RigidCode.self_iff p)

theorem valid (p : Program) : decode (reduce p) = some (normalize (RigidCode.make p)) :=
  roundtrip _

theorem no_complement : ¬ ∃ r : Program, r.Recognizes reduce (fun s => ¬ Yes s) :=
  Diagonal.no_complement reduce Yes reduction

theorem no_decider : ¬ ∃ d : Decider, d.Decides reduce Yes :=
  Diagonal.no_decider reduce Yes reduction

theorem undecidable : ¬ ∃ d : Decider, d.Solves (Diagonal.question reduce Yes) :=
  Diagonal.undecidable reduce Yes reduction

/-- This statement concerns a machine realizing the composed computation
    on the original program encodings. -/
theorem pipeline (solve : DAG.Bits → Bool) (ok : ∀ s, solve s = true ↔ Yes s) :
    ¬ ∃ d : Decider, ∀ p, d.Reports p.encode (solve (reduce p)) :=
  Diagonal.pipeline reduce Yes id solve reduction ok

end JCA.RigidBits

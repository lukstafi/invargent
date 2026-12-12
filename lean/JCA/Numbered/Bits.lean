import JCA.Numbered.Pairs
import JCA.BinaryInput.Check
import JCA.RigidCode.Halting

namespace JCA.Numbered
open RationalWire RationalReplay
variable {S X Y H : Type} {r : S → Nat}

open Turing.Diagonal BinaryInput

/-- All three questions have the same format. A parse failure is a
    negative instance. -/
def language (yes : Pair → Prop) (bits : List Bool) :=
  ∃ q, BinaryInput.decode bits = some q ∧ yes q

theorem write (yes : Pair → Prop) (q : Pair) :
    language yes (codec.pack q) ↔ yes q := by simp [language,roundtrip]

def finiteCode (p : Program) := codec.pack (old (RigidCode.make p))
def code (p : Program) := codec.pack (monitored (RigidCode.make p))

theorem finite_reduction (p : Program) :
    language bounded (finiteCode p) ↔ p.Self :=
  (write ..).trans ((old_iff _).trans (RigidCode.self_iff p))

theorem rational_reduction (p : Program) :
    language rational (code p) ↔ p.Self :=
  (write ..).trans ((monitored_iff _).trans (RigidCode.self_iff p))

theorem infinite_reduction (p : Program) :
    language infinite (code p) ↔ p.Self :=
  (write ..).trans ((unrestricted_iff _).trans (RigidCode.self_iff p))

theorem search (s : List Bool) : (∃ k, accept s k = true) ↔ language rational s := by
  simp only [BinaryInput.accept_iff,language,BinaryInput.decode_iff,rational]

theorem search_infinite (s : List Bool) : (∃ k, accept s k = true) ↔ language infinite s := by
  simp only [search,language,infinite,Plain.same,rational]

theorem halts_iff (p : Program) : (∃ k, accept (code p) k = true) ↔ p.Self :=
  (search _).trans (rational_reduction p)

theorem no_finite : ¬ ∃ d : Decider, d.Decides finiteCode (language bounded) :=
  no_decider _ _ finite_reduction

theorem no_rational : ¬ ∃ d : Decider, d.Decides code (language rational) :=
  no_decider _ _ rational_reduction

theorem no_infinite : ¬ ∃ d : Decider, d.Decides code (language infinite) :=
  no_decider _ _ infinite_reduction

theorem no_negative : ¬ ∃ r : Program, r.Recognizes code (fun s => ¬ language rational s) :=
  no_complement _ _ rational_reduction

end JCA.Numbered

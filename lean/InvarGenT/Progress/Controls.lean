import InvarGenT.Progress.Execute
import InvarGenT.Progress.Client
import InvarGenT.Progress.BandsSafety
import InvarGenT.Progress.Missing

namespace InvarGenT.Progress.Automatic
open Indexed Runtime

theorem missing :
    preview (Missing.test Append.signature) Linear.solve 0 3 = some (false,.unmatched) := by
  decide +kernel

theorem covered :
    preview (Decision.test 0 Sign.key) Linear.piecewise 0 7 =
      some (true,.value (.integer 0)) := by decide +kernel

theorem wrong_key :
    preview (Decision.test 0 Decision.flipped) Linear.piecewise 0 7 = none := by decide

theorem unregistered : preview (Missing.test [Append.nil]) Linear.solve 0 3 = none := by decide

/-- Distinct one-field constructors need a more discriminating table. -/
theorem collision :
    distinct [Sign.packet,Envelope.packet] = false ∧
      distinct [Sign.packet,Sign.packet] = true := by decide

def bands (t b x : Int) :=
  let j := Envelope.job t b
  let v := (engine j).block Envelope.packet.ctor fun _ => Address.integer x
  execute j ((Envelope.input x).push 12 v) 4 >>= fun w => .value (w [])

theorem replay :
    bands (-2) 1 (-3) = .value (.boolean false) ∧
    bands (-2) 2 (-3) = .unmatched ∧
    bands (-2) 0 (-2) = .value (.boolean true) := by decide +kernel

end InvarGenT.Progress.Automatic

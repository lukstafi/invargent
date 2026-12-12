import JCA.Tandem.Meter
import JCA.Tandem.Exponential
import JCA.LowerRun.Controls
import JCA.Monadic.Controls

namespace JCA.Tandem.Controls
open LowerRun.Controls

def counts (same : Bool) :=
  let c := Tandem.run sig (LowerRun.Controls.input same)
  (c.result.n,c.result.size LowerRun.Controls.alphabet,c.ticks)

theorem verdict (same) : (Tandem.run sig (LowerRun.Controls.input same)).result.Yes ↔
    same = true :=
  (measured sig mono LowerRun.Controls.alphabet _).1.trans (source same)

set_option maxRecDepth 4096 in
example : counts true = (26,399,2538) := by rfl

open Words.Controls in
theorem unary : ¬HasAnswer
    (Growth.pre Words.Controls.sig Growth.code
      (Tandem.compile Words.Controls.sig (Words.number (cycle Words.Controls.sig.g))).sample)
    (Growth.post Words.Controls.sig Growth.code) := by
  intro yes
  obtain ⟨σ,h⟩ := (Growth.words_iff Words.Controls.sig Words.Controls.mono
    (cycle Words.Controls.sig.g)).mp yes
  have len := congrArg List.length (h _ (.head _))
  simp [cycle] at len

end JCA.Tandem.Controls

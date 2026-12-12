import JCA.Twice.Double
import JCA.PairWords.Controls

namespace JCA.Twice.Controls
open LowerRun.Controls

theorem verdict (same : Bool) :
    Example sig right (compile sig right PairWords.Controls.code (input same)) ↔ same = true :=
  (reduction sig right PairWords.Controls.code (by decide) PairWords.Controls.inj mono _).trans
    (LowerRun.Controls.source same)

def counts (n : Nat) :=
  let p := Double.tuple sig right n
  (slots (PairWords.extent (n+1) n),written sig right p,3*2^n+n+3)

example : Example sig right (compile sig right PairWords.Controls.code (input true)) :=
  (verdict true).mpr rfl

example : ¬ Example sig right (compile sig right PairWords.Controls.code (input false)) :=
  mt (verdict false).mp (by decide)

end JCA.Twice.Controls

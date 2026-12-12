import JCA.Groups.Reduction
import JCA.LowerRun.Controls

namespace JCA.Groups.Controls
open LowerRun.Controls

theorem verdict (same) : (compile sig right (input same)).Yes ↔ same = true :=
  (reduction sig right mono (by decide) _).trans (source same)

def count (same : Bool) :=
  let p := compile sig right (input same)
  (p.n,(wires p.n).length,(p.d (some true)).length)

example : (compile sig right (input true)).Yes := (verdict true).mpr rfl

example : ¬(compile sig right (input false)).Yes := mt (verdict false).mp (by decide)

end JCA.Groups.Controls

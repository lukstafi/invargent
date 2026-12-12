import InvarGenT.Linear.Coverage
import InvarGenT.Linear.Append

namespace InvarGenT.Linear.Replay
open Indexed Append

/-- Row zero negates the claimed bound. The other two rows state the
    nonnegativity of the tail and of the second argument. -/
def rows : Rows := [((Row.var 2).add (Row.var 1)).negate, Row.var 2, Row.var 1]

def cert : Combination := .mix 1 1 (.source 1) (.mix 1 1 (.source 2) (.source 0))

theorem emitted : Trace.extract rows = some cert := by decide
theorem accepted : cert.check rows := Trace.extract_check emitted
theorem multipliers : (List.range 3).map (fun i => cert.weight i) = [1,1,1] := by decide

theorem no_hypothesis : cert.check (rows.take 2) = false := by decide
theorem wrong_scale :
    (Combination.mix 2 1 (.source 1) (.mix 1 1 (.source 2) (.source 0))).check rows = false :=
  by decide

theorem application (ρ : Val) (hk : 0 ≤ ρ 2) (hm : 0 ≤ ρ 1) :
    holds ρ (le (num 0) (plus k m)) := by
  apply Classical.byContradiction
  intro no
  apply Combination.sound accepted ρ
  simp [rows,Satisfies,Row.Holds]
  change ¬ (0 : Int) ≤ ρ 2 + ρ 1 at no
  omega

end InvarGenT.Linear.Replay

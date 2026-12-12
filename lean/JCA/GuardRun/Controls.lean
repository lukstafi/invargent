import JCA.GuardRun.Compile

namespace JCA.GuardRun.Controls
open Words (Guard CNF GuardVar System Solvable Guarded Allowed Satisfies)

/-- Mirror the switch example in JCA.Words.Controls. The enabled
    equation would identify a nonempty letter with the empty word. -/
def impossible : Guard Bool Unit Unit := ⟨((),true),[.inl true],[]⟩

def run (flag : Bool) := compile true false [[((),flag)]] [impossible] []

theorem enabled : ¬ Solvable (run true).result := by
  rw [run,solvable _ _ _ _ _ (by decide)]
  rintro ⟨σ,v,h⟩
  cases e : v () <;> simp [Guarded,Allowed,Guard.Holds,impossible,e] at h

theorem disabled : Solvable (run false).result := by
  rw [run,solvable _ _ _ _ _ (by decide)]
  exact ⟨fun _ => [],fun _ => false,by
    simp [Guarded,Allowed,Guard.Holds,impossible,Satisfies]⟩

example : (run true).ticks = 1806 := by decide
example : (run false).ticks = 1951 := by decide
example : (packedRun true false [[((),false)]] [impossible] []).result.2.length = 13 := by decide
example : (packedRun true false [[((),false)]] [impossible] []).result.1 = 34 := by decide

def mixed : Guard Bool Unit Unit :=
  ⟨((),true),[.inl true,.inr (),.inl false],[.inr ()]⟩

/-- The two names share their guard. A comparison still scans both
    words and checks the side, then lookup moves on to the next name. -/
def lookup := search (.rest mixed true) [.rest mixed false,.rest mixed true]

example : lookup.result.map Fin.val = some 1 := by decide
example : lookup.ticks = 35 := by decide
example : (compareName (.rest mixed true) (.rest mixed false)).ticks = 16 := by decide

def slack : GuardVar Bool Unit Unit := .slack [((),true),((),false)]
example : (compareName slack slack).ticks = 6 := by decide
example : (search slack [slack,slack]).result.map Fin.val = some 0 := by decide
example : (search slack [.original (),.bit ((),false)]).result = none := by decide

example : (compile true false ([] : CNF Unit) [] ([] : System Bool Unit)).ticks = 9 := by decide

/-- Duplicate templates share names by first occurrence. The last
    equation is unconditional and uses an original unknown. -/
def duplicate := packedRun true false [[((),false)],[((),false)]]
  [impossible,impossible] [([.inr ()],[.inr ()])]

def references := duplicate.result.2.map fun eq =>
  (eq.1.filterMap Sum.getRight?).map Fin.val

example : references[0]? = some [0,1] := by decide
example : references[4]? = some [0,1] := by decide
example : references[26]? = some [68] := by decide
set_option maxRecDepth 2048 in
example : duplicate.ticks = 5158 := by decide

end JCA.GuardRun.Controls

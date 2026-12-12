import JCA.FixedSamples.GuardRun

namespace JCA.FixedSamples.Meter
open DAG Programs LinearExamples

theorem independent_degree {l x : Nat} (m : Nat) (hx : Degree l 1 x 1) :
    Degree l 2 (independentCost x m) (independentCost 1 m) :=
  let check := hx.scan ((hx.scan (Degree.fixed l 0 1)).add (Degree.fixed ..))
  let load := hx.scan (Degree.fixed l 1 (1+1))
  (Degree.fixed l 0 m).scan (load.add check)

variable {S X B : Type} {rank : S → Nat} [DecidableEq S] [DecidableEq X] [DecidableEq B]
    (ss : Roster S) (xs : Roster X) (D C : Constraint rank X) (es : Samples rank X B)

def guardBudget (x d c q m : Nat) := independentCost x m + 1 + budget x d c q m

def guardedRun : DAG.Run (guarded ss xs D C es)
    (guardBudget xs.items.length D.length C.length ss.items.length es.length) :=
  let check := independentRun xs es
  if h : check.result then
    let decision := solver ss xs D C es
    ⟨some decision.result,check.ticks+1+decision.ticks,
      by simp [guarded,← check.correct,h,decision.correct],
      Nat.add_le_add (Nat.add_le_add_right check.bound _) decision.bound⟩
  else
    ⟨none,check.ticks+1,by simp [guarded,← check.correct,h],
      Nat.le_trans (Nat.add_le_add_right check.bound _) (Nat.le_add_right ..)⟩

theorem guard_quartic (x d c q m : Nat) :
    guardBudget x d c q m ≤ guardBudget 1 1 1 q m * (x+d+c+1)^4 := by
  have check := independent_degree m
    (Degree.coordinate (show x ≤ x+d+c by omega))
  have run : Degree (x+d+c) 4 (budget x d c q m) (budget 1 1 1 q m) := quartic ..
  exact ((check.raise (by decide : 2 ≤ 4)).add (Degree.fixed ..)).add run

end JCA.FixedSamples.Meter

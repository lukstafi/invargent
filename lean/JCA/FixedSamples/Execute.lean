import JCA.FixedSamples.InputRun

namespace JCA.FixedSamples
open DAG Programs LinearExamples

variable {S X B : Type} {rank : S → Nat} [DecidableEq X] [DecidableEq S]
    (ss : Roster S) (xs : Roster X) (D C : Constraint rank X) (es : Samples rank X B)
attribute [local instance] tupleEq

namespace Meter

def budget (x d c q m : Nat) :=
  pointsCost x q + paletteCost q m + scanCost d 3 + scanCost c 3 +
    decisionCost (x+q) (d+c) (q^(m+1)) (readCost m) q

def solver : DAG.Run (solve ss xs D C es)
    (budget xs.items.length D.length C.length ss.items.length es.length) :=
  let names := pointsRun xs ss
  let columns := paletteRun ss es.length
  let d := linksRun D
  let c := linksRun C
  let result := decideRun names.result ss columns.result d.result c.result
    (allowed es) (allowedRun es)
  ⟨result.result,names.ticks + columns.ticks + d.ticks + c.ticks + result.ticks,
    by rw [result.correct,names.correct,columns.correct,d.correct,c.correct]; rfl,
    by
      have init := Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add names.bound columns.bound) d.bound) c.bound
      refine Nat.add_le_add init ?_
      refine Nat.le_trans result.bound (Nat.le_of_eq ?_)
      simp only [names.correct,columns.correct,d.correct,c.correct,point_size,palette_size,
        links,List.length_map]⟩

end Meter

def execute : Bool × Nat :=
  let work := Meter.solver ss xs D C es
  (work.result,work.ticks)

theorem execution :
    (execute ss xs D C es).1 = solve ss xs D C es ∧
      (execute ss xs D C es).2 ≤
        Meter.budget xs.items.length D.length C.length ss.items.length es.length :=
  ⟨(Meter.solver ss xs D C es).correct,(Meter.solver ss xs D C es).bound⟩

theorem execute_iff (only : ∀ s, rank s = 0) (base : Tree rank)
    (linear : Independent xs.items es) : (execute ss xs D C es).1 ↔ Plain D C es := by
  rw [(execution ..).1,solve_iff ss xs D C es only base linear]

end JCA.FixedSamples

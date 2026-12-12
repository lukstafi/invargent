import JCA.FixedSamples.RecoverRun
import JCA.FixedSamples.GuardCost

namespace JCA.FixedSamples.Meter
open DAG Programs LinearExamples

variable {S X B : Type} {rank : S → Nat}
    [DecidableEq S] [DecidableEq X]
    (only : ∀ s, rank s = 0) (base : Tree rank)
    (ss : Roster S) (xs : Roster X) (D C : Constraint rank X) (es : Samples rank X B)

attribute [local instance] tupleEq

def buildCost (x d c q m : Nat) :=
  pointsCost x q + paletteCost q m + scanCost d 3 + scanCost c 3 +
    traceCost (x+q) (d+c) (q^(m+1)) (readCost m) q +
    scanCost x (writeCost (x+q) m)

def buildRun : DAG.Run (build only base ss xs D C es)
    (buildCost xs.items.length D.length C.length ss.items.length es.length) :=
  let names := pointsRun xs ss
  let columns := paletteRun ss es.length
  let d := linksRun D
  let c := linksRun C
  let trail := traceRun names.result ss columns.result d.result c.result
    (allowed es) (allowedRun es) (label base)
  have len : trail.result.length ≤ xs.items.length + ss.items.length := by
    rw [trail.correct,fill_length,names.correct,point_size,List.length_nil,Nat.add_zero]
    exact Nat.le_refl _
  let emit := map (fun x : X =>
    Eqn.mk (.hole (.inl x : X ⊕ Column S es.length))
      ((body only (lookup (diagonal (label base)) trail.result (.inl x))).sub
        (fun v => Pattern.hole (.inr v)))) xs.items
    (fun x _ => writeRun only trail.result len (label base) x)
  ⟨emit.result,names.ticks + columns.ticks + d.ticks + c.ticks + trail.ticks + emit.ticks,
    by rw [emit.correct,trail.correct,names.correct,columns.correct,d.correct,c.correct]; rfl,
    by
      have init := Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add names.bound columns.bound) d.bound) c.bound
      refine Nat.add_le_add (Nat.add_le_add init ?_) emit.bound
      refine Nat.le_trans trail.bound (Nat.le_of_eq ?_)
      simp only [names.correct,columns.correct,d.correct,c.correct,point_size,palette_size,
        links,List.length_map]⟩

variable [DecidableEq B]

def synthesisCost (x d c q m : Nat) :=
  guardBudget x d c q m + 1 + buildCost x d c q m

def synthesisRun : DAG.Run (synthesize only base ss xs D C es)
    (synthesisCost xs.items.length D.length C.length ss.items.length es.length) :=
  let initial := guardedRun ss xs D C es
  match h : initial.result with
  | none =>
    ⟨.nonlinear,initial.ticks+1,by rw [synthesize,← initial.correct,h],
      Nat.le_trans (Nat.add_le_add_right initial.bound _) (Nat.le_add_right ..)⟩
  | some false =>
    ⟨.impossible,initial.ticks+1,by rw [synthesize,← initial.correct,h],
      Nat.le_trans (Nat.add_le_add_right initial.bound _) (Nat.le_add_right ..)⟩
  | some true =>
    let out := buildRun only base ss xs D C es
    ⟨.success out.result,initial.ticks+1+out.ticks,
      by rw [synthesize,← initial.correct,h,out.correct],
      Nat.add_le_add (Nat.add_le_add_right initial.bound _) out.bound⟩

end JCA.FixedSamples.Meter

namespace JCA.FixedSamples

def run {S X B : Type} {rank : S → Nat} [DecidableEq S] [DecidableEq X] [DecidableEq B]
    (only : ∀ s, rank s = 0) (base : Tree rank)
    (ss : Programs.Roster S) (xs : Programs.Roster X) (D C : Constraint rank X)
    (es : LinearExamples.Samples rank X B) :=
  let work := Meter.synthesisRun only base ss xs D C es
  (work.result,work.ticks)

end JCA.FixedSamples

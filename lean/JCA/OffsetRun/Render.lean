import JCA.OffsetRun.Gates

namespace JCA.OffsetRun
open Offsets
open Words (Signature Gate)
open GroupRun.Loop (budget)
variable {S A : Type} {rank : S → Nat} {m : Nat} (s : Signature rank)

def renderCost (m k : Nat) := 4*gridCost (m+k) + budget k 49 + budget k 80 + budget m 33 + 6

def table (gs : Array (Gate A (Fin m))) : Output rank :=
  let g := fun i : Fin gs.size => gs[i]
  convert (Problem.mk (m+gs.size) (pre s (sample s g)) (post s (checks s g)))

/-- All four layers go directly on their final tails. The two tagged
    layers share a shape but construct their own unary chains. -/
def render (gs : Array (Gate A (Fin m))) :
    DAG.Run (table s gs) (renderCost m gs.size) :=
  let n := m+gs.size
  let low := checksRun s gs
  let hi := sampleRun s gs
  let a := gridRun s .meet n []
  let p := gridRun s .pins n low.result
  let d := gridRun s .down n hi.result
  let u := gridRun s .up n d.result
  ⟨⟨n,a.result,p.result,u.result⟩,
    low.ticks+hi.ticks+a.ticks+p.ticks+d.ticks+u.ticks+6,
    by
      rw [a.correct,p.correct,u.correct,d.correct,low.correct,hi.correct,List.append_nil]
      simp only [table,convert,pre,post,indexed_append,List.append_assoc]
      rfl,
    by
      have := low.bound
      have := hi.bound
      have := a.bound
      have := p.bound
      have := d.bound
      have := u.bound
      change _ ≤ 4*gridCost n + budget gs.size 49 + budget gs.size 80 + budget m 33 + 6
      omega⟩

def buildCost (m k : Nat) := 5*k + 2 + renderCost m k

def buildRun (gs : List (Gate A (Fin m))) :
    DAG.Run (convert (build s gs)) (buildCost m gs.length) :=
  let t := LowerRun.Meter.array gs
  let p := render s t.result
  ⟨p.result,t.ticks+p.ticks,by rw [p.correct,t.correct]; rfl,
    Nat.add_le_add t.bound (Nat.le_trans p.bound
      (by rw [t.correct,List.size_toArray]; exact Nat.le_refl _))⟩

end JCA.OffsetRun

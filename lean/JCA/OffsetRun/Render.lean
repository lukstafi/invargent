import JCA.OffsetRun.Gates

namespace JCA.OffsetRun
open Offsets
open Words (Signature Gate)
open GroupRun.Loop (budget)
variable {S A : Type} {rank : S → Nat} {m : Nat} (s : Signature rank)

def renderPrice (mode : Plan) (m k : Nat) := 4*layerCost (m+k) (mode.limit (m+k)) +
    budget k 49 + budget k 80 + budget m 33 + 6 + mode.setup (m+k)

abbrev renderFee (mode : Mode) := renderPrice mode.plan
abbrev renderCost (m k : Nat) := renderFee .original m k

def layoutPlan (mode : Plan) (gs : Array (Gate A (Fin m))) : Output rank :=
  let g := fun i : Fin gs.size => gs[i]
  convert (Problem.mk (m+gs.size) (preBy s (mode.key (m+gs.size)).value (sample s g)) (post s (checks s g)))

abbrev layout (mode : Mode) (gs : Array (Gate A (Fin m))) := layoutPlan s mode.plan gs
abbrev table (gs : Array (Gate A (Fin m))) := layout s .original gs

/-- All four layers go directly on their final tails. The two tagged
    layers share a shape but construct their own unary chains. -/
@[inline] def renderExtra (mode : Plan) (gs : Array (Gate A (Fin m)))
    {extra : Clause rank (m+gs.size)} {cost : Nat}
    (add : ∀ tail : Row rank (m+gs.size), DAG.Run (indexed extra ++ tail) cost) :
    DAG.Run (let g := fun i : Fin gs.size => gs[i]
      convert (Problem.mk (m+gs.size) (preBy s (mode.key (m+gs.size)).value (extra ++ sample s g))
        (post s (checks s g)))) (renderPrice mode m gs.size + cost) :=
  let n := m+gs.size
  let key := mode.prepare n
  have le : ∀ i j, key.result.value (n := n) i j ≤ mode.limit n := by
    rw [key.correct]
    exact mode.le
  let low := checksRun s gs
  let hi := sampleRun s gs
  let ex := add hi.result
  let a := emitLayer s key.result le .meet []
  let p := emitLayer s key.result le .pins low.result
  let d := emitLayer s key.result le .down ex.result
  let u := emitLayer s key.result le .up d.result
  ⟨⟨n,a.result,p.result,u.result⟩,
    low.ticks+hi.ticks+a.ticks+p.ticks+d.ticks+u.ticks+6+key.ticks+ex.ticks,
    by
      rw [a.correct,p.correct,u.correct,d.correct,low.correct,ex.correct,hi.correct,List.append_nil,key.correct]
      simp only [convert,preBy,post,indexed_append,List.append_assoc]
      rfl,
    by
      have := ex.bound
      have := low.bound
      have := hi.bound
      have := a.bound
      have := p.bound
      have := d.bound
      have := u.bound
      have := key.bound
      change _ ≤ 4*layerCost n (mode.limit n) + budget gs.size 49 + budget gs.size 80 +
        budget m 33 + 6 + mode.setup n + cost
      omega⟩

def renderPlan (mode : Plan) (gs : Array (Gate A (Fin m))) :
    DAG.Run (layoutPlan s mode gs) (renderPrice mode m gs.size) :=
  let r := renderExtra s mode gs (extra := []) (cost := 0) (fun tail => ⟨tail,0,rfl,Nat.le_refl _⟩)
  ⟨r.result,r.ticks,by rw [r.correct]; simp only [List.nil_append,layoutPlan],
    by simpa only [Nat.add_zero] using r.bound⟩

abbrev renderMode (mode : Mode) (gs : Array (Gate A (Fin m))) := renderPlan s mode.plan gs
abbrev render (gs : Array (Gate A (Fin m))) := renderMode s .original gs

def buildPrice (mode : Plan) (m k : Nat) := 5*k + 2 + renderPrice mode m k

abbrev buildFee (mode : Mode) := buildPrice mode.plan
abbrev buildCost (m k : Nat) := buildFee .original m k

def buildPlan (mode : Plan) (gs : List (Gate A (Fin m))) :
    DAG.Run (convert (buildBy s gs (mode.key (m+gs.length)).value)) (buildPrice mode m gs.length) :=
  let t := inline <| LowerRun.Meter.array gs
  let p := renderPlan s mode t.result
  ⟨p.result,t.ticks+p.ticks,by rw [p.correct,t.correct]; rfl,
    Nat.add_le_add t.bound (Nat.le_trans p.bound
      (by rw [t.correct,List.size_toArray]; exact Nat.le_refl _))⟩

abbrev buildMode (mode : Mode) (gs : List (Gate A (Fin m))) := buildPlan s mode.plan gs
abbrev buildRun (gs : List (Gate A (Fin m))) := buildMode s .original gs

end JCA.OffsetRun

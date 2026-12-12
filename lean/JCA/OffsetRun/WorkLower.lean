import JCA.OffsetRun.GridLower

namespace JCA.OffsetRun
open Offsets
open Words (Gate Signature System)
variable {S A : Type} {rank : S → Nat} {m : Nat} (s : Signature rank)

def spent (mode : Mode) (n : Nat) := 12*labelSum (k := n) (mode.key n).value

def planTicks (mode : Plan) (n : Nat) := 12*labelSum (k := n) (mode.key n).value

theorem render_extra_min (mode : Plan) (gs : Array (Gate A (Fin m)))
    {extra : Clause rank (m+gs.size)} {cost : Nat}
    (add : ∀ tail : Row rank (m+gs.size), DAG.Run (indexed extra ++ tail) cost) :
    planTicks mode (m+gs.size) ≤ (renderExtra s mode gs add).ticks := by
  let n := m+gs.size
  let key := mode.prepare n
  have le : ∀ i j, key.result.value (n := n) i j ≤ mode.limit n := by
    rw [key.correct]
    exact mode.le
  let t := (add (sampleRun s gs).result).result
  have d := emit_min s key.result le .down (.inr rfl) t
  have u := emit_min s key.result le .up (.inl rfl) (emitLayer s key.result le .down t).result
  unfold planTicks
  conv => lhs; rw [← key.correct]
  simp only [renderExtra,key,n,t] at d u ⊢
  omega

theorem render_plan_min (mode : Plan) (gs : Array (Gate A (Fin m))) :
    planTicks mode (m+gs.size) ≤ (renderPlan s mode gs).ticks :=
  render_extra_min s mode gs (extra := []) (cost := 0) (fun tail => ⟨tail,0,rfl,Nat.le_refl _⟩)

theorem build_plan_min (mode : Plan) (ls : List (Gate A (Fin m))) :
    planTicks mode (m+ls.length) ≤ (buildPlan s mode ls).ticks := by
  let a := LowerRun.Meter.array ls
  have h := render_plan_min s mode a.result
  have e : a.result.size = ls.length := (congrArg Array.size a.correct).trans List.size_toArray
  conv => lhs; rw [← e]
  exact Nat.le_trans h (Nat.le_add_left ..)

theorem render_spent (mode : Mode) (gs : Array (Gate A (Fin m))) :
    spent mode (m+gs.size) ≤ (renderMode s mode gs).ticks :=
  render_plan_min s mode.plan gs

theorem build_spent (mode : Mode) (ls : List (Gate A (Fin m))) :
    spent mode (m+ls.length) ≤ (buildMode s mode ls).ticks :=
  build_plan_min s mode.plan ls

theorem run_spent (mode : Mode) (es : System A (Fin m)) :
    spent mode (extent es) ≤ (runMode s mode es).ticks := by
  let gs := LowerRun.Meter.normalize 0 es
  let k := LowerRun.Meter.length gs.result
  let f := LowerRun.offset m k.result
  let ls := LowerRun.Meter.map (LowerRun.Meter.gate (f := f) (d := 4)
    (fun x => ⟨f x,4,rfl,Nat.le_refl _⟩)) gs.result
  have eq : m+k.result+1+ls.result.length = extent es := by
    rw [ls.correct,List.length_map,k.correct,gs.correct,Words.Normalize.gate_count]
    unfold extent
    omega
  have h := build_spent s mode ls.result
  conv at h => lhs; rw [eq]
  exact Nat.le_add_right_of_le (Nat.le_trans h (Nat.le_add_left ..))

private theorem legacy (n : Nat) : 6*n^8 ≤ spent .original n := by
  simp only [spent,Mode.key,Key.value,labelSum,grid_sum]
  have := eighth n
  omega

theorem render_lower (gs : Array (Gate A (Fin m))) :
    6*(m+gs.size)^8 ≤ (render s gs).ticks :=
  Nat.le_trans (legacy _) (render_spent s .original gs)

theorem build_lower (ls : List (Gate A (Fin m))) :
    6*(m+ls.length)^8 ≤ (buildRun s ls).ticks :=
  Nat.le_trans (legacy _) (build_spent s .original ls)

theorem run_lower (es : System A (Fin m)) :
    6*(extent es)^8 ≤ (run s es).ticks :=
  Nat.le_trans (legacy _) (run_spent s .original es)

theorem bind_lower {X Y : Type} {x : X} {a b : Nat}
    (r : DAG.Run x a) (f : X → Y) (t : ∀ y, y = x → DAG.Run (f y) b) :
    (t r.result r.correct).ticks ≤ (r.bind f t).ticks := Nat.le_add_left ..

theorem weaken_lower {X : Type} {x : X} {a b : Nat}
    (r : DAG.Run x a) (h : a ≤ b) : r.ticks ≤ (r.weaken h).ticks := Nat.le_refl _

theorem sat_lower (cs : Words.ThreeSAT.Formula Nat) :
    6*(62*cs.length+1)^8 ≤ (satExecute s cs).2 := by
  let w := BitRun.Word.compile () cs
  have e : extent w.result.2 = 62*cs.length+1 := by rw [w.correct,sat_extent]; rfl
  have h := run_lower s w.result.2
  conv => lhs; rw [← e]
  unfold satExecute BitRun.record satRun
  dsimp only
  refine Nat.le_trans ?_ (bind_lower w (fromWords s) _)
  exact Nat.le_trans h (weaken_lower (run s w.result.2) _)

end JCA.OffsetRun

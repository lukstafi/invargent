import JCA.OffsetRun.GridLower

namespace JCA.OffsetRun
open Offsets
open Words (Gate Signature System)
variable {S A : Type} {rank : S → Nat} {m : Nat} (s : Signature rank)

theorem render_lower (gs : Array (Gate A (Fin m))) :
    6*(m+gs.size)^8 ≤ (render s gs).ticks := by
  let n := m+gs.size
  let t := (sampleRun s gs).result
  have d := grid_min s .down (.inr rfl) n t
  have u := grid_min s .up (.inl rfl) n (gridRun s .down n t).result
  have z := eighth n
  simp only [render,renderMode,gridRun,Mode.prepare,Mode.limit,n,t] at d u z ⊢
  omega

theorem build_lower (ls : List (Gate A (Fin m))) :
    6*(m+ls.length)^8 ≤ (buildRun s ls).ticks := by
  let a := LowerRun.Meter.array ls
  have h := render_lower s a.result
  have e : a.result.size = ls.length := (congrArg Array.size a.correct).trans List.size_toArray
  conv => lhs; rw [← e]
  exact Nat.le_trans h (Nat.le_add_left ..)

theorem run_lower (es : System A (Fin m)) :
    6*(extent es)^8 ≤ (run s es).ticks := by
  let gs := LowerRun.Meter.normalize 0 es
  let k := LowerRun.Meter.length gs.result
  let f := LowerRun.offset m k.result
  let ls := LowerRun.Meter.map (LowerRun.Meter.gate (f := f) (d := 4)
    (fun x => ⟨f x,4,rfl,Nat.le_refl _⟩)) gs.result
  have eq : m+k.result+1+ls.result.length = extent es := by
    rw [ls.correct,List.length_map,k.correct,gs.correct,Words.Normalize.gate_count]
    unfold extent
    omega
  have h := build_lower s ls.result
  conv at h => lhs; rw [eq]
  exact Nat.le_add_right_of_le (Nat.le_trans h (Nat.le_add_left ..))

private theorem bind_lower {X Y : Type} {x : X} {a b : Nat}
    (r : DAG.Run x a) (f : X → Y) (t : ∀ y, y = x → DAG.Run (f y) b) :
    (t r.result r.correct).ticks ≤ (r.bind f t).ticks := Nat.le_add_left ..

private theorem weaken_lower {X : Type} {x : X} {a b : Nat}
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

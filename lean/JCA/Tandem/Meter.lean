import JCA.Tandem.Size

namespace JCA.Tandem.Meter
open Words Normalize DAG LowerRun
variable {S : Type} {rank : S → Nat} {m k : Nat}
    (s : Signature rank)

def cost (m k : Nat) := 53*(m+k) + 76*k + 16

/-- Each gate emits at most three equations with at most six term
    nodes. Charge for the array lookup, the case split, fixed index
    arithmetic, constructors and copying at most three list cells. -/
def examples (gs : Array (Gate (Letter rank) (Fin m))) :
    (js : List (Fin gs.size)) →
      DAG.Run (js.flatMap (fun j => draw s j gs[j])) (68*js.length+1)
  | [] => Run.unit []
  | j :: js =>
    (LowerRun.Meter.step (examples gs js) (fun t => draw s j gs[j] ++ t) 68).weaken
      (by rw [List.length_cons]; omega)

def table (gs : Array (Gate (Letter rank) (Fin m))) : Packet rank :=
  packet s (row s (fun j : Fin gs.size => gs[j]))

theorem table_list (ls : List (Gate (Letter rank) (Fin m))) :
    table s ls.toArray = build s ls := rfl

/-- Generate the two fixed lists once from a shared index list. A
    22-tick template covers the arithmetic, two leaves and an equation. -/
def render (gs : Array (Gate (Letter rank) (Fin m))) :
    DAG.Run (table s gs) (51*(m+gs.size) + 71*gs.size+10) :=
  let n := m+gs.size
  let xs := LowerRun.Meter.range n
  let js := LowerRun.Meter.range gs.size
  let d := LowerRun.Meter.map (f := fun i : Fin n =>
      (⟨.hole (y i),.hole (z i)⟩ : Eqn rank (Place n)))
    (d := 22) (fun _ => ⟨_,22,rfl,Nat.le_refl _⟩) xs.result
  let c := LowerRun.Meter.map (f := fun i : Fin n =>
      (⟨.hole (h i),Pattern.lift s.base⟩ : Eqn rank (Place n)))
    (d := 22) (fun _ => ⟨_,22,rfl,Nat.le_refl _⟩) xs.result
  let a := examples s gs js.result
  ⟨⟨n,d.result,c.result,a.result⟩,
    xs.ticks + js.ticks + d.ticks + c.ticks + a.ticks + 5,
    by rw [d.correct,c.correct,a.correct,xs.correct,js.correct]; rfl,
    by
      have := xs.bound
      have := js.bound
      have hd := d.bound
      have hc := c.bound
      have ha := a.bound
      have hn : xs.result.length = n := by rw [xs.correct,indices_length]
      have hk : js.result.length = gs.size := by rw [js.correct,indices_length]
      omega⟩

def buildRun (ls : List (Gate (Letter rank) (Fin m))) :
    DAG.Run (build s ls) (cost m ls.length) :=
  let gs := LowerRun.Meter.array ls
  let p := render s gs.result
  ⟨p.result,gs.ticks+p.ticks+1,by rw [p.correct,gs.correct,table_list],
    by
      have := gs.bound
      have h := p.bound
      have hn : gs.result.size = ls.length := by rw [gs.correct,List.size_toArray]
      unfold cost
      omega⟩

end JCA.Tandem.Meter

namespace JCA.Tandem
open Words Normalize LowerRun
variable {S : Type} {rank : S → Nat} {m : Nat} (s : Signature rank)

/-- Compile a numbered system, preserving all its original indices.
    The two rows are fully materialized in the result. -/
def run (es : System (Letter rank) (Fin m)) :
    DAG.Run (compile s es) (630*Direct.cells es+76) :=
  let gs := LowerRun.Meter.normalize 0 es
  let k := LowerRun.Meter.length gs.result
  let f := offset m k.result
  let ls := LowerRun.Meter.map
    (LowerRun.Meter.gate (f := f) (d := 4) (fun x => ⟨f x,4,rfl,Nat.le_refl _⟩)) gs.result
  let p := Tandem.Meter.buildRun s ls.result
  ⟨p.result,gs.ticks+k.ticks+ls.ticks+p.ticks+4,
    by
      rw [p.correct,ls.correct]
      unfold f
      rw [k.correct,gs.correct]
      rfl,
    by
      have a := gs.bound
      have b := k.bound
      have c := ls.bound
      have d := p.bound
      have e := k.correct
      have f : ls.result.length = gs.result.length := by rw [ls.correct,List.length_map]
      have g : gs.result.length = symbols es + 3*es.length := by rw [gs.correct,gate_count]
      simp only [LowerRun.Meter.cost,LowerRun.size,Tandem.Meter.cost,Direct.cells] at a d ⊢
      omega⟩

theorem measured (mono : Monadic.Mono rank) (alphabet : List S)
    (es : System (Letter rank) (Fin m)) :
    let r := run s es
    let l := Direct.cells es
    (r.result.Yes ↔ Solvable es) ∧ r.result.size alphabet ≤ alphabet.length + 14 + 99*l ∧
      r.ticks ≤ 630*l + 76 := by
  intro r l
  refine ⟨?_,?_,r.bound⟩
  · rw [r.correct]
    exact reduction s mono es
  · rw [r.correct]
    exact compile_size s alphabet es

end JCA.Tandem

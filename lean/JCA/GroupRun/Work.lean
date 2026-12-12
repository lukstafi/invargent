import JCA.GroupRun.Render

namespace JCA.GroupRun
open Words (Letter Signature System)
open Words.Normalize (emit symbols gate_count)
variable {S : Type} {rank : S → Nat} {m : Nat}

def groups (l : Nat) := 6*l + 1

def curve (n : Nat) := n * (200 * stride n + 12*n + 85)
def budget (l : Nat) := curve (groups l) + 645*l + 60

theorem stride_mono {n k : Nat} (h : n ≤ k) : stride n ≤ stride k :=
  Nat.mul_le_mul h (Nat.add_le_add_right h _)

theorem curve_mono {n k : Nat} (h : n ≤ k) : curve n ≤ curve k :=
  Nat.mul_le_mul h (Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul_left 200 (stride_mono h)) (Nat.mul_le_mul_left 12 h)) _)

theorem build_cost (m k : Nat) : buildCost m k = curve (m+k) + 150*k + 37*m + 16 := by
  rw [buildCost,renderCost,rows_cost,curve]
  unfold Loop.budget
  omega

variable (s : Signature rank) (b : Letter rank)

/-- Keep the original indices and place the suffixes after them.
    A charged array pass makes repeated gate access constant time. -/
def run (es : System (Letter rank) (Fin m)) :
    DAG.Run (compile s b es) (budget (Direct.cells es)) :=
  let gs := LowerRun.Meter.normalize 0 es
  let k := LowerRun.Meter.length gs.result
  let f := LowerRun.offset m k.result
  let ls := LowerRun.Meter.map (LowerRun.Meter.gate (f := f) (d := 4)
    (fun x => ⟨f x,4,rfl,Nat.le_refl _⟩)) gs.result
  let p := buildRun s b ls.result
  ⟨p.result,gs.ticks+k.ticks+ls.ticks+p.ticks+4,
    by
      rw [p.correct,ls.correct]
      unfold f
      rw [k.correct,gs.correct]
      rfl,
    by
      have a := gs.bound
      have u := k.bound
      have c := ls.bound
      have d := p.bound
      have e := k.correct
      have l : ls.result.length = gs.result.length := by rw [ls.correct,List.length_map]
      have g : gs.result.length = symbols es + 3*es.length := by rw [gs.correct,gate_count]
      have le : m + k.result + 1 + ls.result.length ≤ groups (Direct.cells es) :=
        by unfold groups Direct.cells; omega
      have h := curve_mono le
      simp only [LowerRun.Meter.cost,LowerRun.size,build_cost,budget,Direct.cells] at a d h ⊢
      omega⟩

open Polynomial in
def growth : Growth budget := by
  change Growth (fun l => budget l)
  simp only [budget,curve,groups,stride]
  repeat' first | exact linear | exact constant _ | apply plus | apply times

set_option maxRecDepth 4096 in
theorem work_degree (l : Nat) : budget l ≤ budget 1 * (l+1)^3 := growth.le l

end JCA.GroupRun

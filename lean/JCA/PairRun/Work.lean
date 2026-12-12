import JCA.PairRun.Render
import JCA.GroupRun.Work

namespace JCA.PairRun
open PairWords (extent)
open Words (Letter Signature System)
open Words.Normalize (gate_count symbols)
open GroupRun (stride stride_mono)

def groups (l : Nat) := 15*l + 1

def budget (l : Nat) :=
  grid (groups l) + GroupRun.Loop.budget (3*l) (28*l+512) + 99*l + 16

theorem grid_mono {n k : Nat} (h : n ≤ k) : grid n ≤ grid k := by
  rw [grid_cost,grid_cost]
  exact Nat.add_le_add_right (Nat.mul_le_mul h (Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul_left _ (stride_mono h)) (Nat.mul_le_mul_left _ h)) _)) _

variable {S A : Type} {rank : S → Nat} {m : Nat}
    (s : Signature rank) (b : Letter rank) (f : A → Nat) (d : Nat)
    (le : ∀ a, f a ≤ d) (lookup : Lookup f d)

/-- With k suffix gates, the name space has m+k+1 entries. There
    are four further groups per gate. -/
theorem group_count (es : System A (Fin m)) :
    (compile s b f es).n = m + 5*(symbols es + 3*es.length) + 1 := by
  simp only [compile,build,extent,Offsets.program,List.length_map,gate_count]
  omega

/-- Normalize once, number the suffixes by offsets, then render both
    rows. The alphabet parameter d bounds the letter numbers. -/
def run (es : System A (Fin m)) :
    DAG.Run (compile s b f es) (budget (Direct.cells es + d)) :=
  let gs := LowerRun.Meter.normalize 0 es
  let k := LowerRun.Meter.length gs.result
  let idx := LowerRun.offset m k.result
  let ls := LowerRun.Meter.map (LowerRun.Meter.gate (f := idx) (d := 4)
    (fun x => ⟨idx x,4,rfl,Nat.le_refl _⟩)) gs.result
  let p := buildRun s b f d le lookup ls.result
  ⟨p.result,gs.ticks+k.ticks+ls.ticks+p.ticks+4,
    by
      rw [p.correct,ls.correct]
      unfold idx
      rw [k.correct,gs.correct]
      rfl,
    by
      have a := gs.bound
      have c := k.bound
      have e := ls.bound
      have u := p.bound
      have l : ls.result.length = gs.result.length := by rw [ls.correct,List.length_map]
      have g : gs.result.length = symbols es + 3*es.length := by rw [gs.correct,gate_count]
      have h := k.correct
      have i : ls.result.length ≤ 3*(Direct.cells es+d) := by unfold Direct.cells; omega
      have j : extent (m+k.result+1) ls.result.length ≤ groups (Direct.cells es+d) :=
        by unfold extent groups Direct.cells; omega
      have r := grid_mono j
      have t := GroupRun.Loop.mono i
        (show 10*d+6*ls.result.length+512 ≤ 28*(Direct.cells es+d)+512 by omega)
      simp only [LowerRun.Meter.cost,LowerRun.size,buildCost,renderCost,budget,Direct.cells]
        at a u r t ⊢
      omega⟩

/-- Use this instance for a fixed alphabet with constant-time codes. -/
def direct : Lookup f d := fun a => ⟨f a,1,rfl,Nat.succ_pos _⟩

def fast (es : System A (Fin m)) := run s b f d le (direct f d) es

def numbered (es : System (Fin d) (Fin m)) :=
  fast s b Fin.val d (fun a => Nat.le_of_lt a.isLt) es

def expanded (l : Nat) :=
  groups l * (118*stride (groups l) + 36*groups l + 301) + 3 +
    GroupRun.Loop.budget (3*l) (28*l+512) + 99*l + 16

theorem budget_eq (l : Nat) : budget l = expanded l := by rw [budget,grid_cost]; rfl

open Polynomial in
def growth : Growth expanded := by
  let n := plus (times (constant 15) linear) (constant 1)
  let w := times n (plus n (constant 2))
  let body := plus (plus (times (constant 118) w) (times (constant 36) n)) (constant 301)
  let rows := plus (times n body) (constant 3)
  let gate := plus (plus (times (constant 28) linear) (constant 512)) (constant 4)
  let tests := plus (times (times (constant 3) linear) gate) (constant 1)
  exact plus (plus (plus rows tests) (times (constant 99) linear)) (constant 16)

set_option maxRecDepth 4096 in
theorem work_degree (l : Nat) : budget l ≤ budget 1 * (l+1)^3 := by
  rw [budget_eq,budget_eq]
  exact growth.le l

end JCA.PairRun

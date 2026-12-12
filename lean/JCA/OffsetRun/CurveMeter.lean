import JCA.OffsetRun.CurveDecode
import JCA.OffsetRun.Polynomial

namespace JCA.OffsetRun.Curve
open Offsets Words.Normalize
open Words (Signature Gate System)
variable {S A : Type} {rank : S → Nat} {m : Nat}

/-- Shift each coordinate once while putting the renamed gates
    directly on the final tail of repeated products. -/
def shiftOnto (t : List (Gate A (Fin (m+1)))) :
    (ls : List (Gate A (Fin m))) →
    DAG.Run (ls.map (LowerRun.rename Fin.succ) ++ t) (ls.length*9+1)
  | [] => DAG.Run.unit t
  | g :: gs =>
    let f := LowerRun.Meter.gate (f := @Fin.succ m) (d := 1) (fun i => DAG.Run.unit i.succ) g
    (LowerRun.Meter.step (f.both (shiftOnto t gs) List.cons) id 1).weaken
      (by rw [List.length_cons]; omega)

def padRun (ls : List (Gate A (Fin m))) :
    DAG.Run (pad ls) (20*(m+1+ls.length)+10) :=
  let k := LowerRun.Meter.length ls
  let t := GroupRun.Loop.mapOnto (n := m+1+k.result)
    (fun _ => dummy (A := A) (m := m)) (fun _ => DAG.Run.unit _) []
  let out := shiftOnto t.result ls
  ⟨out.result,k.ticks+t.ticks+out.ticks+5,
    by rw [out.correct,t.correct,k.correct,List.map_const',LowerRun.indices_length,List.append_nil]; rfl,
    by
      have := k.bound
      have := out.bound
      have b := t.bound
      conv at b => rhs; rw [k.correct,GroupRun.Loop.budget]
      omega⟩

def groups (es : System A (Fin m)) := 2*(extent es+1)

def budget (n : Nat) := 4*layerCost n (peak n) + 250*n + 35 + (Primes.searchCost (count n)+3)

variable (s : Signature rank)

/-- Compute the normalized gates, shift them onto the padded tail,
    prepare the prime, then write all four layers. -/
def run (es : System A (Fin m)) :
    DAG.Run (compile s es) (budget (groups es)) :=
  let gates := LowerRun.Meter.normalize 0 es
  let k := LowerRun.Meter.length gates.result
  let f := LowerRun.offset m k.result
  let numbered := LowerRun.Meter.map (LowerRun.Meter.gate (f := f) (d := 4)
    (fun x => ⟨f x,4,rfl,Nat.le_refl _⟩)) gates.result
  let padded := padRun numbered.result
  let out := buildPlan s plan padded.result
  ⟨out.result,gates.ticks+k.ticks+numbered.ticks+padded.ticks+out.ticks+4,
    by
      rw [out.correct,padded.correct,numbered.correct]
      unfold f
      rw [k.correct,gates.correct]
      rfl,
    by
      have a := gates.bound
      have b := k.bound
      have c := numbered.bound
      have p := padded.bound
      have d := out.bound
      have g : gates.result.length = symbols es + 3*es.length := by rw [gates.correct,gate_count]
      have e := k.correct
      have l : numbered.result.length = gates.result.length := by rw [numbered.correct,List.length_map]
      have total : m+k.result+1+1+padded.result.length = groups es := by
        rw [padded.correct,size]
        unfold groups extent
        omega
      change _ ≤ buildPrice plan (m+k.result+1+1) padded.result.length at d
      simp only [buildPrice,renderPrice,plan,total] at d
      simp only [GroupRun.Loop.budget,LowerRun.Meter.cost,LowerRun.size,budget] at a d ⊢
      omega⟩

def execute (es : System A (Fin m)) := BitRun.record (run s es)

end JCA.OffsetRun.Curve

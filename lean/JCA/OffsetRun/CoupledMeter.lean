import JCA.OffsetRun.CoupledReduction
import JCA.OffsetRun.Polynomial

namespace JCA.OffsetRun.Coupled
open Offsets Words.Normalize
open Words (Gate Signature)
variable {S A : Type} {rank : S → Nat} {m : Nat}
    (s : Signature rank)

def glueRun (gs : Array (Gate A (Fin m))) (tail : Row rank (m+gs.size)) :
    DAG.Run (indexed (glue (fun j : Fin gs.size => gs[j]) rank) ++ tail)
      (GroupRun.Loop.budget (m+gs.size) 41) :=
  let f := fun i : Fin (m+gs.size) =>
    (⟨var (.z i),var (.y (source (fun j : Fin gs.size => gs[j]) i))⟩ :
      Eqn rank (Fin (width (m+gs.size))))
  let r := GroupRun.Loop.mapOnto f (d := 40) (fun i => ⟨f i,40,rfl,Nat.le_refl _⟩) tail
  r.change (by simp [glue,indexed,f,Function.comp_def,number,Eqn.map,var,Pattern.sub])

def price (m k : Nat) := buildPrice plan m k + GroupRun.Loop.budget (m+k) 41

def buildRun (gs : List (Gate A (Fin m))) :
    DAG.Run (convert (build s gs)) (price m gs.length) :=
  let t := inline <| LowerRun.Meter.array gs
  let p := renderExtra s plan t.result (glueRun t.result)
  ⟨p.result,t.ticks+p.ticks,by rw [p.correct,t.correct]; rfl,
    by
      have a := t.bound
      have b := p.bound
      have eq : t.result.size = gs.length := by rw [t.correct,List.size_toArray]
      conv at b => rhs; rw [eq]
      unfold price buildPrice
      omega⟩

def budget (n : Nat) := 4*layerCost n (peak n) + 240*n + 25 + (Primes.searchCost (count n)+3)

def run (es : Words.System A (Fin m)) :
    DAG.Run (compile s es) (budget (extent es)) :=
  let gates := LowerRun.Meter.normalize 0 es
  let k := LowerRun.Meter.length gates.result
  let f := LowerRun.offset m k.result
  let numbered := LowerRun.Meter.map (LowerRun.Meter.gate (f := f) (d := 4)
    (fun x => ⟨f x,4,rfl,Nat.le_refl _⟩)) gates.result
  let out := buildRun s numbered.result
  ⟨out.result,gates.ticks+k.ticks+numbered.ticks+out.ticks+4,
    by
      rw [out.correct,numbered.correct]
      unfold f
      rw [k.correct,gates.correct]
      rfl,
    by
      have a := gates.bound
      have b := k.bound
      have c := numbered.bound
      have d := out.bound
      have g : gates.result.length = symbols es + 3*es.length := by rw [gates.correct,gate_count]
      have e := k.correct
      have l : numbered.result.length = gates.result.length := by rw [numbered.correct,List.length_map]
      have total : m+k.result+1+numbered.result.length = extent es := by unfold extent; omega
      change _ ≤ price (m+k.result+1) numbered.result.length at d
      simp only [price,buildPrice,renderPrice,plan,total] at d
      simp only [GroupRun.Loop.budget,LowerRun.Meter.cost,LowerRun.size,budget] at a d ⊢
      omega⟩

def execute (es : Words.System A (Fin m)) := BitRun.record (run s es)

end JCA.OffsetRun.Coupled

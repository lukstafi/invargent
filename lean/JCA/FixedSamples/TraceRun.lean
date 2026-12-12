import JCA.FixedSamples.Trace
import JCA.DAG.EqualityRun

namespace JCA.FixedSamples.Meter
open DAG

variable {V A : Type} {k n : Nat}

def first (p : V → Bool) (visit : ∀ v, DAG.Run (p v) k) :
    (vs : List V) → DAG.Run (vs.find? p) (scanCost vs.length k)
  | [] => (DAG.Run.unit none).weaken (by simp [scanCost])
  | v::rest =>
    let test := visit v
    if yes : test.result then
      ⟨some v,test.ticks+1,by simp [List.find?_cons,← test.correct,yes],
        by
          rw [List.length_cons,scan_succ]
          exact Nat.add_le_add_right (Nat.le_trans test.bound (Nat.le_add_right ..)) _⟩
    else
      let more := first p visit rest
      ⟨more.result,test.ticks+more.ticks+1,by simp [List.find?_cons,← test.correct,yes,more.correct],
        by
          rw [List.length_cons,scan_succ]
          exact Nat.add_le_add_right (Nat.add_le_add test.bound more.bound) _⟩

def fillCost (l p k : Nat) := scanCost l (scanCost p (k+1)+1)

def fillRun (vs : Space V) (fallback : V) (ask : Trace A V → Bool)
    (test : ∀ r, r.length ≤ n → DAG.Run (ask r) k) :
    (xs : List A) → (r : Trace A V) → xs.length + r.length ≤ n →
      DAG.Run (fill vs fallback ask xs r) (fillCost xs.length vs.list.length k)
  | [], r, _ => (DAG.Run.unit r).weaken (by simp [fillCost,scanCost])
  | x::xs, r, bound =>
    let trial := fun v => (test ((x,v)::r) (by simp only [List.length_cons] at *; omega)).visit
    let found := first (fun v => ask ((x,v)::r)) trial vs.list
    let chosen := found.result.getD fallback
    let next := (x,chosen)::r
    have le : xs.length + next.length ≤ n := by
      simp only [List.length_cons] at bound
      simp only [next,List.length_cons]
      omega
    let more := fillRun vs fallback ask test xs next le
    ⟨more.result,found.ticks + 1 + more.ticks + 1,
      by rw [more.correct,fill]; simp [next,chosen,pick,found.correct],
      by
        simp only [fillCost,List.length_cons,scan_succ]
        exact Nat.add_le_add_right
          (Nat.add_le_add (Nat.add_le_add_right found.bound _) more.bound) _⟩

variable [DecidableEq A]

def lookupRun (fallback : V) (r : Trace A V) (x : A) (le : r.length ≤ n) :
    DAG.Run (lookup fallback r x) (probeCost n + 1) :=
  let hit := first (fun p : A × V => decide (x = p.1)) (fun _ => DAG.Run.unit _) r
  ⟨(hit.result.getD (x,fallback)).2,hit.ticks + 1,by rw [hit.correct]; rfl,
    Nat.add_le_add_right (Nat.le_trans hit.bound (scan_mono le (Nat.le_refl _))) _⟩

end JCA.FixedSamples.Meter

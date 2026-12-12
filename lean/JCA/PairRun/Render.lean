import JCA.PairRun.First
import JCA.PairRun.Markers
import JCA.PairRun.Gates

namespace JCA.PairRun
open PairWords
open Words (Letter Signature Gate)
variable {S A : Type} {rank : S → Nat} {m : Nat}
    (s : Signature rank) (b : Letter rank) (f : A → Nat)
    (d : Nat) (le : ∀ a, f a ≤ d) (lookup : Lookup f d)

def grid (n : Nat) := meetCost n + GroupRun.Loop.budget n (pinCost n) +
  GroupRun.Loop.budget n (markerCost n)

def renderCost (m k d : Nat) :=
  grid (extent m k) + GroupRun.Loop.budget k (10*d+6*k+512) + 6

def table (gs : Array (Gate A (Fin m))) : Packet rank :=
  let n := extent m gs.size
  let g := fun i : Fin gs.size => gs[i]
  ⟨n,indexed (meet rank n),indexed (pins s b n),indexed (sample s b f g)⟩

/-- Each call to a gate selector reads an array. The marker list is
    written directly onto the tail of six-equation gate tests. -/
def render (gs : Array (Gate A (Fin m))) :
    DAG.Run (table s b f gs) (renderCost m gs.size d) :=
  let n := extent m gs.size
  let g := fun i : Fin gs.size => gs[i]
  let a := meetRun rank n
  let p := pinsRun s b n
  let t := comparisons s b f d le lookup g
  let e := markersRun s b g t.result
  ⟨⟨n,a.result,p.result,e.result⟩,a.ticks+p.ticks+e.ticks+t.ticks+6,
    by
      rw [a.correct,p.correct,e.correct,t.correct]
      simp only [table,sample,indexed_append,n,g],
    Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add a.bound p.bound) e.bound) t.bound) _⟩

def buildCost (m k d : Nat) := 5*k+2 + renderCost m k d

def buildRun (ls : List (Gate A (Fin m))) :
    DAG.Run (build s b f ls) (buildCost m ls.length d) :=
  let gs := LowerRun.Meter.array ls
  let out := render s b f d le lookup gs.result
  ⟨out.result,gs.ticks+out.ticks,
    by rw [out.correct,gs.correct]; rfl,
    Nat.add_le_add gs.bound (Nat.le_trans out.bound
      (by rw [gs.correct,List.size_toArray]; exact Nat.le_refl _))⟩

open GroupRun (stride)

theorem grid_cost (n : Nat) : grid n = n*(118*stride n + 36*n + 301) + 3 := by
  have sum (a b c : Nat) : n*a+1+(n*b+1)+(n*c+1) = n*(a+b+c)+3 := by
    rw [Nat.mul_add,Nat.mul_add]
    omega
  simp only [grid,meetCost,pinCost,markerCost,GroupRun.Loop.budget]
  rw [sum]
  congr 2
  omega

end JCA.PairRun

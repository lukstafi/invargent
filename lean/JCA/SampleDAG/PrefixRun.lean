import JCA.SampleDAG.Certificate
import JCA.DAG.CheckRun

namespace JCA.SampleDAG
open DAG

variable {S : Type} {rank : S → Nat} {n m k r : Nat}

/-- Enumerate the two domains, mark gates that avoid the input name,
    then scan the prefix. Charge even for membership probes after i. -/
def earlierCost (n k r : Nat) :=
  k + n + (closeCost k (gateCost r (probeCost k)) + scanCost n (chainCost 1 (probeCost k)))

def freshCost (n k r : Nat) := n + scanCost n (earlierCost n k r + 2)

namespace Scheme
variable (B : Scheme rank n m k) (arity : ∀ g, rank g ≤ r) (u : Mask n)

def earlierRun (i : Fin n) (x : Fin m) :
    DAG.Run (B.earlier i x) (earlierCost n k r) :=
  let G := DAG.graph B.nodes
  let test := fun (seen : List (Fin k)) (j : Fin n) =>
    decide (¬ j < i) || decide (B.roots.get j ∈ seen)
  let scan := (G.permittedRun arity (fun y => decide (y ≠ x))).bind
    (fun seen => (Space.fin n).list.all (test seen)) fun seen e =>
      have le : seen.length ≤ k := by
        rw [e]
        simpa [G,DAG.graph] using G.space.length_close (fun seen i =>
          (G.read i).permits (fun y => decide (y ≠ x)) seen)
      Run.all (p := test seen) (fun j => (Run.unit (decide (¬ j < i))).disj
        (Run.member (B.roots.get j) seen le)) (Space.fin n).list
  ⟨scan.result,k+n+scan.ticks,scan.correct,
    Nat.add_le_add_left (by simpa [G,DAG.graph,chainCost] using scan.bound) _⟩

def freshAtRun (i : Fin n) :
    DAG.Run (B.freshAt u i) (earlierCost n k r + 2) :=
  if h : u.get i then
    match e : (DAG.graph B.nodes).read (B.roots.get i) with
    | .input x => (B.earlierRun arity i x).visit.visit.change (by simp [freshAt,h,e])
    | .node .. => (Run.unit false).visit.change (by simp [freshAt,h,e]) |>.weaken (by omega)
  else (Run.unit true).change (by simp [freshAt,h]) |>.weaken (by omega)

def freshRun : DAG.Run (B.fresh u) (freshCost n k r) :=
  let t := Run.all (p := B.freshAt u) (B.freshAtRun arity u) (Space.fin n).list
  ⟨t.result,n+t.ticks,t.correct,Nat.add_le_add_left (by simpa using t.bound) _⟩

end Scheme
end JCA.SampleDAG

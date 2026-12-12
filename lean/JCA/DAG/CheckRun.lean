import JCA.DAG.VerifyRun
import JCA.DAG.Check

namespace JCA.DAG
variable {S X I : Type} {rank : S → Nat} {n m k r : Nat}

/-- Per root, allow one permission closure and a lookup of that root. -/
def rootCost (k r : Nat) := closeCost k (gateCost r (probeCost k)) + probeCost k + 1

def scopeCost (n k r : Nat) := scanCost n (rootCost k r)

def checkCost (n m k d c r : Nat) :=
  chainCost (scopeCost n k r) (verifyCost (m+k) d c r)

@[inline] def Gate.permitRun [DecidableEq I] (arity : ∀ g, rank g ≤ r) (ok : X → Bool)
    (seen : List I) (len : seen.length ≤ k) :
    (g : Gate rank X I) → Run (g.permits ok seen) (gateCost r (probeCost k))
  | .input x => (Run.unit (ok x)).weaken (by simp [gateCost])
  | .node f a =>
    (Run.all (p := fun i => decide (i ∈ seen)) (fun i => Run.member i seen len)
      (List.ofFn a)).weaken (scan_mono (by simpa using arity f) (Nat.le_refl _)) |>.visit

def Graph.permittedRun [DecidableEq I] (G : Graph rank X I)
    (arity : ∀ g, rank g ≤ r) (ok : X → Bool) :
    Run (G.permitted ok) (closeCost G.space.list.length (gateCost r (probeCost G.space.list.length))) :=
  G.space.closeRun (fun seen i => (G.read i).permits ok seen)
    (fun seen len i => (G.read i).permitRun arity ok seen len)

namespace Plan
variable (B : Plan rank n k) (u : Mask n)

def atRootRun (arity : ∀ g, rank g ≤ r) (j : Fin n) :
    Run (B.atRoot u j) (rootCost k r) :=
  let root := B.roots.get j
  let G := graph B.nodes
  if h : u.get j then
    let fixed := match G.read root with
      | .input i => decide (i = j)
      | .node .. => false
    (Run.unit fixed).visit.change (by
      simp [atRoot,h,G,root,fixed]
      cases (graph B.nodes).read (B.roots.get j) <;> rfl) |>.weaken
      (by simp [rootCost,probeCost,scanCost]; omega)
  else
    let ok := fun i => u.get i && decide (i < j)
    let scan := (G.permittedRun arity ok).bind (fun seen => decide (root ∈ seen))
      fun seen e =>
        have le : seen.length ≤ G.space.list.length := e ▸ G.space.length_close _
        Run.member root seen le
    scan.visit.change (by simp [atRoot,h,G,root,ok]) |>.weaken
      (by simp [rootCost,G,graph])

def scopeRun (arity : ∀ g, rank g ≤ r) : Run (B.scope u) (scopeCost n k r) :=
  (Run.all (p := B.atRoot u) (B.atRootRun u arity) (Space.fin n).list).weaken
    (by simp [scopeCost])

end Plan

/-- Count the graph checks on every plan, whether accepted or rejected.
    The budget depends only on table sizes, equation counts and arity. -/
def checkRun [DecidableEq S] (arity : ∀ g, rank g ≤ r)
    (u : Mask n) (P : Problem rank n m) (B : Plan rank n k) :
    Run (check u P B) (checkCost n m k P.assumptions.length P.goals.length r) :=
  ((B.scopeRun u arity).conj
    ((join P B).verifyRun arity (left k P.assumptions) (left k P.goals))).weaken
    (by simp [checkCost,chainCost,join,left])

end JCA.DAG

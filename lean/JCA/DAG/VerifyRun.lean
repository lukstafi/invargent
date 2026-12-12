import JCA.DAG.EqualityRun
import JCA.DAG.Verifier

namespace JCA.DAG
variable {I S X : Type} {rank : S → Nat} {r k : Nat}

def readyCost (s r k : Nat) := scanCost k (gateCost r (probeCost s))
def acyclicCost (s r k : Nat) := closeCost s (readyCost s r k) + scanCost s (probeCost s)
def legalCost (s r k : Nat) := chainCost (scanCost k 1) (acyclicCost s r k)

def verifyCost (s d c r : Nat) :=
  tableCost s d r + chainCost (legalCost s r (s^2)) (scanCost c (probeCost (s^2)))

theorem Gate.children_length (arity : ∀ g, rank g ≤ r) (g : Gate rank X I) :
    g.children.length ≤ r := by
  cases g with
  | input => exact Nat.zero_le _
  | node f a => simpa only [children,List.length_ofFn] using arity f

namespace Graph
variable [DecidableEq I] [DecidableEq S] [DecidableEq X] (G : Graph rank X I)

private def atPair (i : I) (p : I × I) :=
  if i = p.1 then (G.read p.2).children else []

omit [DecidableEq S] [DecidableEq X] in
private theorem atPair_length (arity : ∀ g, rank g ≤ r) (i : I) (p : I × I) :
    (G.atPair i p).length ≤ r := by
  unfold atPair
  split
  · exact Gate.children_length arity _
  · exact Nat.zero_le _

/-- Fuse the flat-map with the child test. Each pair contributes one
    head inspection and at most r membership probes. -/
@[inline] def readyRun (arity : ∀ g, rank g ≤ r) (pairs : Edges I) (len : pairs.length ≤ k)
    (seen : List I) (le : seen.length ≤ G.space.list.length) (i : I) :
    Run (ready (G.dependencies pairs) seen i) (readyCost G.space.list.length r k) :=
  let probe := fun j => decide (j ∈ seen)
  let test := fun p => (G.atPair i p).all probe
  let run := fun p =>
    (Run.all (p := probe) (fun j => Run.member j seen le) (G.atPair i p)).weaken
      (scan_mono (G.atPair_length arity i p) (Nat.le_refl _)) |>.visit
  (Run.all (p := test) run pairs).change
    (by rw [ready,dependencies,List.all_flatMap]; rfl) |>.weaken
      (scan_mono len (Nat.le_refl _))

@[inline] def acyclicRun (arity : ∀ g, rank g ≤ r) (pairs : Edges I) (len : pairs.length ≤ k) :
    Run (acyclic G.space (G.dependencies pairs)) (acyclicCost G.space.list.length r k) :=
  let test := ready (G.dependencies pairs)
  let closure := G.space.closeRun test (fun seen le i => G.readyRun arity pairs len seen le i)
  closure.bind (fun xs => G.space.list.all fun i => decide (i ∈ xs)) fun xs e =>
    have le : xs.length ≤ G.space.list.length := e ▸ G.space.length_close test
    Run.all (p := fun i => decide (i ∈ xs)) (fun i => Run.member i xs le) G.space.list

@[inline] def legalRun (arity : ∀ g, rank g ≤ r) (pairs : Edges I) (len : pairs.length ≤ k) :
    Run (G.legal pairs) (legalCost G.space.list.length r k) :=
  let agree := fun p : I × I => (G.read p.1).agree (G.read p.2)
  let ok := (Run.all (p := agree) (fun p => Run.unit (agree p)) pairs).weaken
    (scan_mono len (Nat.le_refl _))
  ok.conj (G.acyclicRun arity pairs len)

def verifyRun (arity : ∀ g, rank g ≤ r) (D C : Edges I) :
    Run (G.verify D C) (verifyCost G.space.list.length D.length C.length r) :=
  (G.tableRun arity D).bind
    (fun ps => G.legal ps && C.all fun e => has ps e.1 e.2) fun ps eq =>
      have len : ps.length ≤ G.space.list.length^2 := eq ▸ G.table_length D
      (G.legalRun arity ps len).conj (Run.all (p := fun e : I × I => has ps e.1 e.2)
        (fun e => hasRun ps len e.1 e.2) C)

end Graph
end JCA.DAG

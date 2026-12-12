import JCA.SampleDAG.Verifier
import JCA.Polynomial

namespace JCA.SampleDAG
open Polynomial LinearExamples
open Certificate (rebuildBound inspectionsBound)
open DAG (scanCost chainCost gateCost closeCost verifyCost)

variable {f g h : Nat → Nat}

private def one := constant 1
private def scan (s : Growth f) (b : Growth g) : Growth (fun l => scanCost (f l) (g l)) :=
  plus (times s (plus b one)) one

private def chain (p : Growth f) (q : Growth g) : Growth (fun l => chainCost (f l) (g l)) :=
  plus (plus p q) one

private def gate (b : Growth f) : Growth (fun l => gateCost l (f l)) :=
  plus (scan linear b) one

private def closure (s : Growth f) (b : Growth g) : Growth (fun l => closeCost (f l) (g l)) :=
  let probe := scan s one
  let step := scan s (chain probe b)
  plus (times s (plus step (plus probe one))) one

private def capGrowth : Growth cap := by
  change Growth (fun l => cap l)
  simp only [cap,bound,rebuildBound,inspectionsBound,height,retained]
  repeat' first | exact linear | exact constant _ | apply plus | apply times

theorem cap_degree (l : Nat) : cap l ≤ cap 1 * (l+1)^9 := capGrowth.le l

private def graphGrowth (s : Growth f) (d : Growth g) (c : Growth h) :
    Growth (fun l => graphCost (f l) (g l) (h l) l) :=
  let pairs := square s
  let setup := plus (plus (plus s pairs) (times (constant 2) (plus d c))) one
  let probe := scan pairs one
  let start := chain (chain one (scan d one)) probe
  let trans := scan pairs (plus probe one)
  let rule := chain (chain (chain start trans) (gate probe)) (scan pairs (gate one))
  let equality := closure pairs rule
  let ready := scan pairs (gate (scan s one))
  let legal := chain (scan pairs one) (plus (closure s ready) (scan s (scan s one)))
  plus setup (plus equality (chain legal (scan c probe)))

private def freshGrowth : Growth (fun l => freshCost l (cap l) l) :=
  let mark := closure capGrowth (gate (scan capGrowth one))
  let prior := scan linear (chain one (scan capGrowth one))
  let root := plus (plus (plus capGrowth linear) (plus mark prior)) (constant 2)
  plus linear (scan linear root)

private def totalGrowth : Growth polynomial :=
  let common := graphGrowth (plus linear capGrowth) linear linear
  let sample := graphGrowth (plus capGrowth linear) linear (constant 0)
  let checks := chain (chain freshGrowth common) (scan linear sample)
  plus (plus (plus linear one) (constant 64)) checks

/-- The signature's maximum arity may grow with the input. -/
theorem work_degree (l : Nat) :
    polynomial l ≤ polynomial 1 * (l+1)^73 := totalGrowth.le l

end JCA.SampleDAG

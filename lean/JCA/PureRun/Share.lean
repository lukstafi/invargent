import JCA.PureRun.Table

namespace JCA.PureRun.Shared
open GroundPin renaming Alphabet → Kit
open Meter (tabulate tabulate_eq vectorCost)
variable {S : Type} {rank : S → Nat} (A : Kit rank) {k : Nat}

/-- Per-child fee for a comparison, branch and predecessor.
    Reserve the same per-row fee for the one nullary row. -/
def rowCost (r : Nat) := vectorCost r 3 + 4

def cellRun (i : Fin (k+1)) : DAG.Cell rank 0 (k+1) × Nat :=
  if i.val = 0 then
    (.node A.a ⟨#[],by simp [A.zero]⟩,rowCost (rank A.g))
  else
    let r := tabulate (f := link A i) (d := 3) (fun j => (link A i j,3)) (fun _ => rfl)
    (.node A.g r.1,r.2+4)

theorem cell_eq (i : Fin (k+1)) :
    cellRun A i = (DAG.cellOf (gate A i),rowCost (rank A.g)) := by
  rw [cellRun,gate]
  split
  · rw [DAG.cellOf]
    congr 2
    apply Vector.ext
    intro j hj
    rw [A.zero] at hj
    omega
  · rw [tabulate_eq]
    rfl

def tableRun (k : Nat) : DAG.Table rank 0 (k+1) × Nat :=
  tabulate (cellRun A) (cell_eq A)

theorem table_eq (k : Nat) :
    tableRun A k = (table A k,vectorCost (k+1) (rowCost (rank A.g))) :=
  tabulate_eq (cellRun A) (cell_eq A)

def scan : List Nat → Nat × Nat
  | [] => (0,1)
  | h::hs =>
    let r := scan hs
    (max h r.1,r.2+4)

theorem scan_eq (hs : List Nat) : scan hs = (peak hs,hs.length*4+1) := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    simp only [scan,ih,peak,List.length_cons,Nat.succ_mul]

def writeCost (r : Nat) (p : Packet) := p.width*4+1 +
  vectorCost (peak p.labels+1) (rowCost r) + 4

def write (p : Packet) : Document rank × Nat :=
  let size := scan p.labels
  let data := tableRun A size.1
  (⟨p,size.1,data.1⟩,size.2+data.2+4)

theorem write_eq (p : Packet) : write A p = (encode A p,writeCost (rank A.g) p) := by
  rw [write,scan_eq,table_eq]
  rfl

def cost (r m B : Nat) (ws : List Nat) :=
  Meter.cost m B ws + writeCost r (compile m B ws) + 1

def run (m B : Nat) (ws : List Nat) :
    DAG.Run (encode A (compile m B ws)) (cost (rank A.g) m B ws) :=
  let a := PureRun.run m B ws
  let b := write A a.result
  ⟨b.1,a.ticks+b.2+1,
    by rw [show b = _ from write_eq _ _,a.correct],
    by
      rw [show b = _ from write_eq _ _,a.correct]
      exact Nat.succ_le_succ (Nat.add_le_add_right a.bound _)⟩

theorem exact_ticks (m B : Nat) (ws : List Nat) :
    (run A m B ws).ticks = cost (rank A.g) m B ws := by
  simp only [run,write_eq,DAG.Work.correct,PureRun.exact_ticks,cost]

end JCA.PureRun.Shared

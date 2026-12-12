import JCA.PureRun.Optimal
import JCA.PureRun.Flat
import JCA.Partition.Controls

namespace JCA.PureRun.Controls
open Partition.Controls (arity yes no inputs_valid split_yes unsplit)
open GroundPin renaming Alphabet → Kit
variable {S : Type} {rank : S → Nat}

/-- k extra children, with continuation through the last one. -/
def kit (k : Nat) : Kit (arity (k+1)) := ⟨false,rfl,true,⟨k,Nat.lt_succ_self k⟩⟩
def middle : Kit (arity 3) := ⟨false,rfl,true,⟨1,by decide⟩⟩

def compact (m B : Nat) (ws : List Nat) :=
  let out := run m B ws
  let p := out.result
  (p.width,p.d.length,p.c.length,p.labels.sum,peak p.labels,p.cells,out.ticks)

def shared (A : Kit rank) (m B : Nat) (ws : List Nat) :=
  let out := Shared.run A m B ws
  (out.result.nodes.size,out.result.cells,out.ticks)

def flat (A : Kit rank) (m B : Nat) (ws : List Nat) :=
  let out := Flat.run A m B ws
  (out.result.cells,out.ticks)

def small := run 1 3 [1,1,1]

example : small.result.d = [(5,6),(7,8),(9,10),(11,12)] := by decide +kernel
example : small.result.c = [(0,1),(0,2),(0,3),(0,4)] := by decide +kernel
example : small.result.labels = [0,14,15,16,17,0,14,0,1,0,1,0,1] := by decide +kernel

example : (Flat.line middle 2 []).1 = [true,false,true,false,false,false,false] := by
  decide +kernel

def pointers :=
  let t := (Shared.tableRun middle 2).1
  (Partition.names 3).map fun i => ((DAG.graph t).read i).children.map Fin.val

example : pointers = [[],[0,0,0],[0,1,0]] := by decide +kernel

example : compact 0 15 [] = (1,0,0,0,0,3,27) := by decide +kernel
example : compact 1 3 [1,1,1] = (13,4,4,79,17,51,205) := by decide +kernel
example : compact 2 15 [4,5,6,4,5,6] = (73,32,32,4021,139,339,935) := by decide +kernel
example : compact 2 15 [4,4,4,6,6,6] = (73,32,32,4022,139,339,935) := by decide +kernel

example : shared (kit 0) 0 15 [] = (1,5,58) := by decide +kernel
example : shared (kit 0) 1 3 [1,1,1] = (18,87,607) := by decide +kernel
example : flat (kit 0) 0 15 [] = (3,39) := by decide +kernel
example : flat (kit 0) 1 3 [1,1,1] = (130,1079) := by decide +kernel

example : shared (kit 0) 2 15 [4,5,6,4,5,6] = (140,619,3895) := by
  simp only [shared,Shared.exact_ticks,DAG.Work.correct,Shared.cells_eq,Vector.size_toArray]
  decide +kernel
example : shared (kit 1) 2 15 [4,4,4,6,6,6] = (140,758,5015) := by
  simp only [shared,Shared.exact_ticks,DAG.Work.correct,Shared.cells_eq,Vector.size_toArray]
  decide +kernel
example : flat (kit 0) 2 15 [4,5,6,4,5,6] = (4360,41589) := by
  simp only [flat,Flat.exact_ticks,DAG.Work.correct,Flat.cells_eq,Packet.exact_written]
  decide +kernel
example : flat (kit 1) 2 15 [4,4,4,6,6,6] = (8383,61709) := by
  simp only [flat,Flat.exact_ticks,DAG.Work.correct,Flat.cells_eq,Packet.exact_written]
  decide +kernel

theorem distinction (A : Kit rank) :
    (Shared.run A 2 15 [4,5,6,4,5,6]).result.Yes ∧
    ¬ (Shared.run A 2 15 [4,4,4,6,6,6]).result.Yes ∧
    (Flat.run A 2 15 [4,5,6,4,5,6]).result.Yes rank ∧
    ¬ (Flat.run A 2 15 [4,4,4,6,6,6]).result.Yes rank := by
  have left := inputs_valid.1.iff_feasible.mpr ⟨_,split_yes⟩
  have right : ¬ no.Triples := fun h => unsplit (inputs_valid.2.iff_feasible.mp h)
  have good : weights yes = [4,5,6,4,5,6] := by decide
  have bad : weights no = [4,4,4,6,6,6] := by decide
  rw [←good,←bad]
  exact ⟨(Shared.measured A inputs_valid.1).1.mpr left,
    fun h => right ((Shared.measured A inputs_valid.2).1.mp h),
    (Flat.measured A inputs_valid.1).1.mpr left,
    fun h => right ((Flat.measured A inputs_valid.2).1.mp h)⟩

end JCA.PureRun.Controls

import JCA.PureRun.Share

namespace JCA.PureRun.Shared
open GroundPin renaming Alphabet → Kit
open Partition (Instance names names_size constant_sum)
variable {S : Type} {rank : S → Nat} (A : Kit rank)

/-- One cell for the last index, then one constructor and every
    child pointer per gate. Root pointers are in the packet. -/
def Document.cells (d : Document rank) :=
  d.packet.cells + 1 + ((names (d.last+1)).map (fun i =>
    1 + ((DAG.graph d.nodes).read i).children.length)).sum

theorem table_size (k : Nat) :
    ((names (k+1)).map (fun i =>
      1 + ((DAG.graph (table A k)).read i).children.length)).sum =
    1 + k*(1+rank A.g) := by
  rw [names,Binary.map_ofFn,List.ofFn_succ,List.sum_cons]
  simp only [id_eq,table,DAG.read_tableOf,gate,Fin.val_zero,Fin.val_succ,Nat.succ_ne_zero,
    ↓reduceIte,DAG.Gate.children,List.length_ofFn,A.zero,Nat.add_zero]
  simpa only [names,Binary.map_ofFn,names_size] using congrArg (1+·)
    ((constant_sum (names k) (1+rank A.g)).trans (by rw [names_size]))

theorem cells_eq (p : Packet) :
    (encode A p).cells = p.cells + 2 + peak p.labels*(1+rank A.g) := by
  simp only [Document.cells,encode,table_size]
  omega

variable {R : Instance} (promise : R.Three)
include promise

theorem space : (encode A (packet R)).cells ≤ (15+5*rank A.g)*unary R + 5 := by
  rw [cells_eq]
  have h := Nat.mul_le_mul_right (1+rank A.g) (max_height promise)
  rw [Nat.mul_add (5*unary R),Nat.mul_one,Nat.mul_right_comm 5] at h
  have := cells promise
  rw [Nat.add_mul 15]
  omega

theorem work : cost (rank A.g) R.groups R.capacity (weights R) ≤
    (100+40*rank A.g)*(unary R+1) := by
  change Meter.cost _ _ _ + writeCost _ (packet R) + 1 ≤ _
  rw [writeCost,width promise,Meter.vectorCost,rowCost,Meter.vectorCost]
  have len : peak (packet R).labels+1 ≤ 5*unary R+1 := Nat.succ_le_succ (max_height promise)
  have t := Nat.mul_le_mul_right (rank A.g*8+2+4+5) len
  rw [Nat.succ_mul (5*unary R),Nat.mul_add (5*unary R),Nat.mul_add (5*unary R),
      Nat.mul_add (5*unary R),←Nat.mul_assoc (5*unary R) (rank A.g) 8,
      Nat.mul_right_comm 5] at t
  have := effort promise
  rw [Nat.mul_succ (100+40*rank A.g),Nat.add_mul 100,Nat.mul_assoc 40]
  rw [Nat.mul_assoc 5] at t
  simp only [show 3+5 = 8 from rfl]
  omega

theorem measured :
    let out := run A R.groups R.capacity (weights R)
    (out.result.Yes ↔ R.Triples) ∧ out.result.packet.Shape A ∧
    out.result.nodes.size ≤ 5*unary R+1 ∧
    out.result.cells ≤ (15+5*rank A.g)*unary R+5 ∧
    out.ticks ≤ (100+40*rank A.g)*(unary R+1) := by
  intro out
  rw [show out.result = encode A (packet R) from out.correct]
  exact ⟨(correct A _).trans (reduction R A promise),shape R A,
    by rw [Vector.size_toArray]; exact Nat.succ_le_succ (max_height promise),
    space A promise,Nat.le_trans out.bound (work A promise)⟩

end JCA.PureRun.Shared

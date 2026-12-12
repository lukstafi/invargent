import JCA.BitPins.Run

namespace JCA.BitPins.Emit
open Partition (Instance names names_size constant_sum)
open Meter (cost)
variable (R : Instance)

/-- Coordinates, three cells per edge, and the header and all cells
    of every example. Each pin names a fixed small term. -/
def cells (p : Packet) :=
  p.width + 3*(p.premise.length + p.conclusion.length) + p.rows.length +
    (p.rows.map List.length).sum

private theorem length_blocks (ws : List Nat) (base : Nat) :
    (blocks base ws).length = ws.sum := by
  induction ws generalizing base with
  | nil => rfl
  | cons w ws ih => simp [blocks,star,ih]

private theorem table (w a : Nat) : ((rows w a).map List.length).sum = (depth a+1)*w := by
  simp [rows,List.map_map,Function.comp_def,row,constant_sum,Nat.succ_mul,Nat.add_comm w]

theorem cell_count : cells (packet R) = R.width + 6*(R.groups*R.capacity) +
    (depth R.inputs.length+1) + (depth R.inputs.length+1)*R.width := by
  rw [dimensions]
  simp only [cells,assemble,length_blocks,weights,R.total,constant_sum,names_size,table,
    Instance.width]
  simp only [rows,List.length_cons,List.length_map,List.length_range]
  omega

theorem ticks : cost R.groups R.capacity (weights R) =
    14*(R.groups*R.capacity) + 8*R.items + 13*R.groups + 5*R.width +
      depth R.inputs.length*(R.width*12+11) + 23 := by
  simp only [cost,Meter.fee,Meter.rowCost,weights,R.total,List.length_map,names_size,
    Instance.width,R.counts.1,R.counts.2.1]
  omega

theorem linear_work :
    let out := run R.groups R.capacity (weights R)
    cells out.result ≤ out.ticks ∧ out.ticks ≤ 12*cells out.result + 11 := by
  let out := run R.groups R.capacity (weights R)
  have packet_eq : out.result = packet R := out.correct
  have time : out.ticks = cost R.groups R.capacity (weights R) := exact_ticks ..
  change cells out.result ≤ out.ticks ∧ out.ticks ≤ 12*cells out.result + 11
  rw [time,packet_eq,ticks,cell_count,Nat.succ_mul (depth R.inputs.length),
    Nat.mul_add (depth R.inputs.length),←Nat.mul_assoc (depth R.inputs.length)]
  have width := (R.size binary).1
  rw [Nat.mul_succ] at width
  omega

variable {R} (promise : R.Three)
include promise

/-- Linear in unary mass times the number of samples. -/
theorem bound : cost R.groups R.capacity (weights R) ≤
    24*(unary R + 1)*(depth R.inputs.length + 1) := by
  have width := (promise.size binary).1
  have count := promise.number
  have sum : unary R = R.groups*R.capacity + R.items := by rw [unary,R.total]
  have le : R.width*12+11 ≤ 24*(unary R+1) := by omega
  rw [ticks,Nat.mul_succ (24*(unary R+1)),Nat.mul_comm (24*(unary R+1))]
  have := Nat.mul_le_mul_left (depth R.inputs.length) le
  omega

theorem degree : cost R.groups R.capacity (weights R) ≤ 24*(unary R+1)^2 := by
  have le : R.inputs.length ≤ unary R := by
    rw [R.counts.1,Nat.mul_succ,unary,R.total,promise.number]
    omega
  rw [Nat.pow_two,←Nat.mul_assoc]
  exact Nat.le_trans (bound promise) (Nat.mul_le_mul_left _
    (Nat.succ_le_succ (Nat.le_trans (depth_le _) le)))

theorem measured {S : Type} {rank : S → Nat} (M : Markers rank) :
    let out := run R.groups R.capacity (weights R)
    WellFormed out.result ∧ (Yes M out.result ↔ R.Triples) ∧
    out.ticks ≤ 24*(unary R+1)*(depth R.inputs.length+1) := by
  intro out
  rw [show out.result = packet R from out.correct]
  exact ⟨valid R,(correct M R).trans (triples M promise),
    Nat.le_trans out.bound (bound promise)⟩

end JCA.BitPins.Emit

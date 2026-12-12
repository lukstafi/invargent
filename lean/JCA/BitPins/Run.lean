import JCA.BitPins.Meter

namespace JCA.BitPins.Emit
open DAG

namespace Meter

/-- Emit each block onto the list built by its successors. Length
    travels with the result, so the weight list needs only one pass. -/
def blocksRun (base : Nat) : List Nat → List Edge × Nat × Nat
  | [] => ([],0,1)
  | w::ws =>
    let rest := blocksRun (base+w+1) ws
    let edge := fill (fun i => ((base,base+i+1),3)) w rest.1 0
    (edge.1,rest.2.1+1,edge.2+rest.2.2+7)

def fee (ws : List Nat) := ws.sum*7 + ws.length*8 + 1

theorem blocks_eq (base : Nat) (ws : List Nat) :
    blocksRun base ws = (blocks base ws,ws.length,fee ws) := by
  induction ws generalizing base with
  | nil => rfl
  | cons w ws ih =>
    rw [blocksRun,ih,fill_eq (f := fun i => (base,base+i+1)) (c := 3) (fun _ => rfl)]
    simp only [blocks,star,fee,List.sum_cons,List.length_cons,Nat.add_mul,Nat.succ_mul]
    congr 2
    omega

def produce (m B : Nat) (ws : List Nat) : Packet × Nat :=
  let mass := if m = 0 then 0 else m*B
  let a := mass+m
  let premise := blocksRun a ws
  let bins := fill (fun _ => (B,1)) m [] 0
  let conclusion := blocksRun 0 bins.1
  let width := a+(mass+premise.2.1)
  let examples := rowsRun width a
  (⟨width,premise.1,conclusion.1,examples.1⟩,
    premise.2.2+bins.2+conclusion.2.2+examples.2+12)

def cost (m B : Nat) (ws : List Nat) :=
  fee ws + (m*5+1) + (m*B*7 + m*8 + 1) +
    rowCost (m*(B+1)+(m*B+ws.length)) (m*(B+1)) + 12

theorem produce_eq (m B : Nat) (ws : List Nat) :
    produce m B ws = (compile m B ws,cost m B ws) := by
  have eq : (if m = 0 then 0 else m*B) = m*B := by
    split
    · subst m; simp
    · rfl
  simp only [produce,eq,←Nat.mul_succ,blocks_eq,
    fill_eq (f := fun _ => B) (c := 1) (fun _ => rfl),List.map_const',List.length_range,
    List.append_nil,rows_eq,List.sum_replicate_nat,List.length_replicate,fee,Nat.zero_add,
    compile,assemble,cost]

end Meter
open Meter (cost produce produce_eq)

/-- The runtime arguments are two numbers and a list of numbers.
    The reference lists and bound occur only in specifications. -/
def run (m B : Nat) (ws : List Nat) : DAG.Run (compile m B ws) (cost m B ws) :=
  let r := produce m B ws
  ⟨r.1,r.2,congrArg Prod.fst (produce_eq ..),Nat.le_of_eq (congrArg Prod.snd (produce_eq ..))⟩

theorem exact_ticks (m B : Nat) (ws : List Nat) :
    (run m B ws).ticks = cost m B ws := congrArg Prod.snd (produce_eq ..)

end JCA.BitPins.Emit

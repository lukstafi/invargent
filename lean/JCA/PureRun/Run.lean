import JCA.PureRun.Shape
import JCA.PureRun.Meter

namespace JCA.PureRun
open Partition (Instance names_size)
open GroundPin renaming Alphabet → Kit

def run (m B : Nat) (ws : List Nat) : DAG.Run (compile m B ws) (Meter.cost m B ws) :=
  let r := Meter.produce m B ws
  ⟨r.1,r.2,congrArg Prod.fst (Meter.exact ..),Nat.le_of_eq (congrArg Prod.snd (Meter.exact ..))⟩

theorem exact_ticks (m B : Nat) (ws : List Nat) :
    (run m B ws).ticks = Meter.cost m B ws := congrArg Prod.snd (Meter.exact ..)

def Packet.cells (p : Packet) := p.width + 3*(p.d.length+p.c.length) + 1 + p.width

variable (R : Instance)

def unary := (weights R).sum + R.items

theorem unary_eq : unary R = R.groups*R.capacity + R.items := by
  rw [unary,weights,R.total]

theorem cost_eq : Meter.cost R.groups R.capacity (weights R) =
    23*(R.groups*R.capacity) + 20*R.items + 49*R.groups + 27 := by
  simp only [Meter.cost,BitPins.Emit.Meter.fee,Meter.heightsCost,Meter.itemCost,weights,
    R.total,List.length_map,names_size,Nat.mul_add,Nat.mul_one,←Nat.mul_assoc R.groups]
  omega

variable {R} (promise : R.Three)
include promise

theorem width : (packet R).width = 2*unary R + 1 := by
  rw [width_eq,count,unary_eq,promise.number]
  omega

theorem cells : (packet R).cells ≤ 10*unary R + 3 := by
  rw [Packet.cells,width promise,(lengths R).1,(lengths R).2,Nat.mul_succ,unary_eq,promise.number]
  omega

theorem effort : Meter.cost R.groups R.capacity (weights R) ≤ 37*unary R + 27 := by
  rw [cost_eq,unary_eq,promise.number]
  omega

theorem measured {S : Type} {rank : S → Nat} (A : Kit rank) :
    let out := run R.groups R.capacity (weights R)
    let p := out.result
    (LinearExamples.Plain (p.D rank) (p.C rank) [p.exampleAt A] ↔ R.Triples) ∧
    p.Shape A ∧ p.width = 2*unary R+1 ∧ p.cells ≤ 10*unary R+3 ∧
    out.ticks ≤ 37*unary R+27 := by
  intro out
  rw [show out.result = packet R from out.correct]
  exact ⟨reduction R A promise,shape R A,width promise,cells promise,
    Nat.le_trans out.bound (effort promise)⟩

end JCA.PureRun

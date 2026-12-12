import JCA.BitPins.Packet
import JCA.DAG.Meter

namespace JCA.BitPins.Emit.Meter
variable {X : Type}

/-- Start at n-1 and prepend. The body pays for its own work.
    Four extra ticks cover the loop test, decrement, cons and call. -/
@[nospecialize] def fill (entry : Nat → X × Nat) : Nat → List X → Nat → List X × Nat
  | 0, tail, t => (tail,t+1)
  | n+1, tail, t =>
    let next := entry n
    fill entry n (next.1 :: tail) (t+next.2+4)

theorem fill_eq {entry : Nat → X × Nat} {f : Nat → X} {c : Nat}
    (ok : ∀ i, entry i = (f i,c)) (n : Nat) (tail : List X) (t : Nat) :
    fill entry n tail t = ((List.range n).map f ++ tail,t+n*(c+4)+1) := by
  induction n generalizing tail t with
  | zero => simp [fill]
  | succ n ih =>
    rw [fill,ok,ih,List.range_succ,List.map_append,List.append_assoc,Nat.succ_mul]
    congr 1
    omega

theorem half (n : Nat) : depth (n+1) = depth ((n+1)/2) + 1 := by
  have step (d : Nat) : depth (n+1) ≤ d+1 ↔ depth ((n+1)/2) ≤ d := by
    rw [depth_iff,depth_iff,Nat.pow_succ,Nat.div_lt_iff_lt_mul Nat.zero_lt_two]
  apply Nat.le_antisymm ((step _).mpr (Nat.le_refl _))
  cases h : depth (n+1) with
  | zero =>
    have small := (depth_iff ..).mp (Nat.le_of_eq h)
    simp at small
  | succ d => exact Nat.succ_le_succ ((step _).mp (Nat.le_of_eq h))

private def loop : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, acc, t => (acc,t+2)
  | _+1, 0, acc, t => (acc,t+2)
  | fuel+1, n+1, acc, t => loop fuel ((n+1)/2) (acc+1) (t+6)

private theorem loop_eq (fuel n acc t : Nat) (le : n ≤ fuel) :
    loop fuel n acc t = (acc+depth n,t+depth n*6+2) := by
  induction fuel generalizing n acc t with
  | zero => simp [loop,show n = 0 by omega,depth]
  | succ fuel ih =>
    cases n with
    | zero => simp [loop,depth]
    | succ n =>
      rw [loop,ih _ _ _ (by omega),half,Nat.succ_mul]
      congr 1 <;> omega

/-- Six ticks per halving step include the fuel check and update. -/
def digits (n : Nat) := loop n n 0 0

theorem digits_eq (n : Nat) : digits n = (depth n,depth n*6+2) := by
  simp [digits,loop_eq _ _ _ _ (Nat.le_refl n)]

def rowRun (w a i : Nat) : Row × Nat :=
  fill (fun j => (if j < a then some ((j+1).testBit i) else none,8)) w [] 0

theorem row_eq (w a i : Nat) : rowRun w a i = (row w a i,w*12+1) := by
  let f := fun j : Nat => if j < a then some ((j+1).testBit i) else none
  rw [rowRun,fill_eq (f := f) (c := 8) (fun _ => rfl)]
  simp [row,f]

def rowCost (w a : Nat) := w*5 + depth a*(w*12+11) + 8

def rowsRun (w a : Nat) : List Row × Nat :=
  let d := digits a
  let base := fill (fun _ => (some false,1)) w [] 0
  let extra := fill (rowRun w a) d.1 [] 0
  (base.1 :: extra.1,base.2+extra.2+d.2+4)

theorem rows_eq (w a : Nat) : rowsRun w a = (rows w a,rowCost w a) := by
  rw [rowsRun,digits_eq,fill_eq (f := fun _ => some false) (c := 1) (fun _ => rfl),
    fill_eq (row_eq w a)]
  simp only [rows,List.append_nil,Nat.zero_add,rowCost,Nat.mul_add]
  congr 1
  omega

end JCA.BitPins.Emit.Meter

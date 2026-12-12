import JCA.PureRun.Packet

namespace JCA.PureRun.Meter
open BitPins.Emit.Meter (fill fill_eq blocksRun fee)
open BitPins.Emit (star blocks)
variable {X : Type}

/-- Prepend blocks in reverse order, preserving forward order in
    the output. Each worker writes directly onto its supplied tail. -/
@[nospecialize] def chunks (emit : Nat → List X → List X × Nat) :
    Nat → List X → Nat → List X × Nat
  | 0, tail, t => (tail,t+1)
  | k+1, tail, t =>
    let r := emit k tail
    chunks emit k r.1 (t+r.2+4)

theorem chunks_eq {emit : Nat → List X → List X × Nat} {f : Nat → List X} {c : Nat}
    (h : ∀ i tail, emit i tail = (f i ++ tail,c)) (n : Nat) (tail : List X) (t : Nat) :
    chunks emit n tail t = ((List.range n).flatMap f ++ tail,t+n*(c+4)+1) := by
  induction n generalizing tail t with
  | zero => simp [chunks]
  | succ n ih =>
    simp only [chunks,h,ih,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.append_assoc,Nat.succ_mul]
    congr 1
    omega

def itemRun : List Nat → List Nat × Nat
  | [] => ([],1)
  | w::ws =>
    let tail := itemRun ws
    let first := fill (fun i => (i,1)) (w+1) tail.1 0
    (first.1,first.2 + tail.2 + 6)

def itemCost (ws : List Nat) := ws.sum*5+ws.length*12+1

theorem item_eq (ws : List Nat) : itemRun ws = (items ws,itemCost ws) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [itemRun,ih,fill_eq (f := fun i => i) (c := 1) (fun _ => rfl)]
    simp only [items,List.flatMap_cons,List.map_id',itemCost,List.sum_cons,List.length_cons,
      Nat.add_mul,Nat.succ_mul,Nat.zero_add]
    congr 1
    omega

def groupRun (m B j : Nat) (tail : List Nat) : List Nat × Nat :=
  let a := start m B j
  let r := fill (fun i => (a+i,1)) (B+1) tail 0
  (r.1,r.2+7)

theorem group_eq (m B j : Nat) (tail : List Nat) :
    groupRun m B j tail =
      ((List.range (B+1)).map (start m B j + ·) ++ tail,(B+1)*5+8) := by
  rw [groupRun,fill_eq (f := (start m B j + ·)) (c := 1) (fun _ => rfl)]
  simp

def heightsRun (m B : Nat) (ws : List Nat) : List Nat × Nat :=
  let ys := itemRun ws
  let rs := fill (fun j => (start m B j,7)) m ys.1 0
  let ls := fill (fun _ => (0,1)) m rs.1 0
  let ts := chunks (groupRun m B) m ls.1 0
  (ts.1,ys.2+rs.2+ls.2+ts.2+4)

def heightsCost (m B : Nat) (ws : List Nat) :=
  itemCost ws + (m*11+1) + (m*5+1) + (m*((B+1)*5+12)+1) + 4

theorem heights_eq (m B : Nat) (ws : List Nat) :
    heightsRun m B ws = (heights m B ws,heightsCost m B ws) := by
  simp only [heightsRun,item_eq,fill_eq (f := start m B) (c := 7) (fun _ => rfl),
    fill_eq (f := fun _ => 0) (c := 1) (fun _ => rfl),chunks_eq (group_eq m B),
    List.map_const',List.length_range,Nat.zero_add,heights,targets,heightsCost]

def produce (m B : Nat) (ws : List Nat) : Packet × Nat :=
  let n := if m = 0 then 0 else m*(B+1)
  let tips := blocksRun (n+m+m+1) ws
  let d := fill (fun j => (bridge n m j,6)) m tips.1 0
  let c := fill (fun j => ((0,j+1),2)) n [] 0
  let h := heightsRun m B ws
  (⟨d.1,c.1,h.1⟩,tips.2.2+d.2+c.2+h.2+16)

def cost (m B : Nat) (ws : List Nat) :=
  fee ws + (m*10+1) + (m*(B+1)*6+1) + heightsCost m B ws + 16

theorem exact (m B : Nat) (ws : List Nat) :
    produce m B ws = (compile m B ws,cost m B ws) := by
  have eq : (if m = 0 then 0 else m*(B+1)) = m*(B+1) := by
    split
    · subst m; simp
    · rfl
  simp only [produce,eq,BitPins.Emit.Meter.blocks_eq,
    fill_eq (f := bridge (m*(B+1)) m) (c := 6) (fun _ => rfl),
    fill_eq (f := fun j => (0,j+1)) (c := 2) (fun _ => rfl),
    List.append_nil,Nat.zero_add,heights_eq,cost,compile,star]

end JCA.PureRun.Meter

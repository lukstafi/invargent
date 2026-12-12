import JCA.PureRun.Order

namespace JCA.PureRun
open Partition (Instance names names_nd names_size slots_nd index_at)
open PurePin (Edges)
open PurePin.Blocks (Port h atPort)
open BitPins.Emit (blocks blocks_eq star range_map)

/-- The hub at coordinate zero has height zero. Store one height for
    each later coordinate. The two edge lists mention no constructors. -/
structure Packet where
  d : Edges Nat
  c : Edges Nat
  heights : List Nat
deriving Repr, DecidableEq

def Packet.labels (p : Packet) := 0 :: p.heights
def Packet.width (p : Packet) := p.labels.length

def start (m B j : Nat) := (m+1)*(B+B+1) + j*(B+B+1)

def targets (m B : Nat) :=
  (List.range m).flatMap fun j => (List.range (B+1)).map (start m B j + ·)

def items (ws : List Nat) := ws.flatMap (fun w => List.range (w+1))

def heights (m B : Nat) (ws : List Nat) :=
  targets m B ++ (List.replicate m 0 ++ ((List.range m).map (start m B) ++ items ws))

def bridge (n m j : Nat) := (n+j+1,n+m+j+1)

def compile (m B : Nat) (ws : List Nat) : Packet :=
  let n := m*(B+1)
  ⟨(List.range m).map (bridge n m) ++ blocks (n+m+m+1) ws,
    star 0 n,heights m B ws⟩

variable (R : Instance)

def weights := (names R.items).map R.weight

def packet := compile R.groups R.capacity (weights R)

theorem targets_eq : targets R.groups R.capacity = R.inputs.map (atPort R) := by
  rw [targets,Instance.inputs,Partition.slots,List.map_flatMap]
  have ids : List.range R.groups = (names R.groups).map Fin.val := by
    simpa using range_map id R.groups
  rw [ids,List.flatMap_map]
  congr 1
  funext j
  rw [range_map,Partition.row,List.map_map]
  rfl

theorem items_eq : items (weights R) = R.outputs.map (fun y => y.pos.val) := by
  rw [items,weights,List.flatMap_map,Instance.outputs,Partition.slots,List.map_flatMap]
  congr 1
  funext i
  rw [Partition.row,List.map_map]
  simpa using range_map id (R.weight i+1)

theorem heights_eq : (packet R).heights = (tail R).map (h R) := by
  change heights _ _ (weights R) = _
  simp only [heights,targets_eq,items_eq,tail,List.map_append,List.map_map,
    Function.comp_def,item_height]
  simp only [h,List.map_const',names_size]
  rw [range_map]
  rfl

theorem labels_eq : (packet R).labels = (order R).map (h R) := by
  rw [Packet.labels,heights_eq,order,List.map_cons]
  rfl

theorem width_eq : (packet R).width = (order R).length := by
  rw [Packet.width,labels_eq,List.length_map]

def rename {X Y : Type} (f : X → Y) (e : X × X) := (f e.1,f e.2)

theorem d_eq : (packet R).d = (PurePin.Blocks.D R).map (rename (number R)) := by
  change (List.range R.groups).map (bridge _ _) ++ blocks _ (weights R) = _
  rw [weights,blocks_eq _ _ _ (names_nd _),range_map,PurePin.Blocks.D,List.map_append,
    List.map_map,List.map_map,←R.counts.1]
  rfl

theorem c_eq : (packet R).c = (PurePin.Blocks.C R).map (rename (number R)) := by
  change star 0 (R.groups*(R.capacity+1)) = _
  rw [←R.counts.1,star,PurePin.Blocks.C,List.map_map]
  apply List.ext_getElem
  · simp
  · intro i h h'
    rw [List.getElem_map,List.getElem_range,List.getElem_map]
    simp only [Function.comp_def,rename,number,Nat.zero_add]
    exact congrArg (fun j => (0,j+1)) (index_at (slots_nd _) _ _).symm

end JCA.PureRun

import JCA.PurePin.Reduction
import JCA.BitPins.Run

namespace JCA.PureRun
open Partition (Instance names names_size mem_slots)
open PurePin.Blocks (Port h)
open PurePin.Blocks.Port

variable (R : Instance)

/-- Keep each item center immediately before its tips. -/
def item (y : R.Output) : Port R :=
  Fin.cases (center y.row) (fun i => tip ⟨y.row,i⟩) y.pos

def tail :=
  R.inputs.map target ++ ((names R.groups).map left ++
    ((names R.groups).map right ++ R.outputs.map (item R)))

def order := hub :: tail R

def offset := R.inputs.length + R.groups + R.groups + 1

def number : Port R → Nat
  | hub => 0
  | target i => R.inputs.idxOf i + 1
  | left j => R.inputs.length + j.val + 1
  | right j => R.inputs.length + R.groups + j.val + 1
  | center i => offset R + R.outputs.idxOf ⟨i,0⟩
  | tip t => offset R + R.outputs.idxOf ⟨t.row,t.pos.succ⟩

theorem count : (order R).length = 1 + 2*(R.groups*R.capacity) + 3*R.groups + R.items := by
  simp only [order,tail,List.length_cons,List.length_append,List.length_map,names_size,
    R.counts.1,R.counts.2.1,Nat.mul_succ]
  omega

private theorem select {X Y : Type} [DecidableEq X] {xs : List X}
    {x : X} (f : X → Y) (m : x ∈ xs) :
    (xs.map f)[xs.idxOf x]? = some (f x) := by
  rw [List.getElem?_map,List.getElem?_eq_getElem (List.idxOf_lt_length m),Partition.lookup m]
  rfl

private theorem skip {X Y : Type} {xs : List X} {ys : List Y}
    (f : X → Y) (i : Nat) :
    (xs.map f ++ ys)[xs.length + i]? = ys[i]? := by
  rw [List.getElem?_append_right (by simp),List.length_map,Nat.add_sub_cancel_left]

private theorem first {X Y : Type} {xs : List X} {ys : List Y}
    (f : X → Y) {i : Nat} (lt : i < xs.length) :
    (xs.map f ++ ys)[i]? = (xs.map f)[i]? :=
  List.getElem?_append_left (by simpa using lt)

private theorem nth {Y : Type} (f : R.Group → Y) (i : R.Group) :
    ((names R.groups).map f)[i.val]? = some (f i) := by
  simp [names,List.getElem?_map,List.getElem?_ofFn]

private theorem item_at (y : R.Output) :
    (order R)[offset R + R.outputs.idxOf y]? = some (item R y) := by
  rw [order,tail,offset,Nat.succ_add,List.getElem?_cons_succ,Nat.add_assoc,Nat.add_assoc]
  rw [skip,List.getElem?_append_right (by simp),List.length_map,names_size,Nat.add_sub_cancel_left,
    List.getElem?_append_right (by simp),List.length_map,names_size,Nat.add_sub_cancel_left]
  exact select _ (mem_slots _)

theorem inverse (x : Port R) : (order R)[number R x]? = some x := by
  cases x with
  | hub => rfl
  | target i =>
    rw [order,number,List.getElem?_cons_succ,tail,first (xs := R.inputs) _ (List.idxOf_lt_length (mem_slots i))]
    exact select _ (mem_slots _)
  | left j =>
    rw [order,number,List.getElem?_cons_succ,tail,skip,first _ (by simp)]
    exact nth _ _ _
  | right j =>
    rw [order,number,List.getElem?_cons_succ,tail,Nat.add_assoc,skip,
      List.getElem?_append_right (by simp),List.length_map,names_size,Nat.add_sub_cancel_left,
      first _ (by simp)]
    exact nth _ _ _
  | center i => exact item_at R ⟨i,0⟩
  | tip t =>
    obtain ⟨i,p⟩ := t
    exact item_at R ⟨i,p.succ⟩

theorem in_range (x : Port R) : number R x < (order R).length :=
  (List.getElem?_eq_some_iff.mp (inverse R x)).choose

theorem item_height (y : R.Output) : h R (item R y) = y.pos.val := by
  obtain ⟨i,p⟩ := y
  refine Fin.cases ?_ (fun j => ?_) p <;> rfl

end JCA.PureRun

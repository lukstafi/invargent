import JCA.PurePin.Blocks

namespace JCA.PurePin
open Pattern Partition LinearExamples
open GroundPin renaming Alphabet → Kit
variable {S H : Type} {rank : S → Nat}

namespace Blocks
variable (R : Instance)

/-- The premise consists of disjoint item stars and disjoint bridges.
    The conclusion is one more star on entirely separate coordinates. -/
inductive Port (R : Instance) where
  | hub
  | target (i : R.Input)
  | left (j : R.Group)
  | right (j : R.Group)
  | center (i : R.Item)
  | tip (t : R.Token)
deriving DecidableEq
open Port

def ports := [hub] ++ R.inputs.map target ++ (names R.groups).map left ++
  (names R.groups).map right ++ (names R.items).map center ++ R.tokens.map tip

theorem all (x : Port R) : x ∈ ports R := by
  cases x <;> simp [ports,Instance.inputs,Instance.tokens]

def bridge (j : R.Group) : Port R × Port R := (left j,right j)
def edge (t : R.Token) : Port R × Port R := (center t.row,tip t)
def D : Edges (Port R) := (names R.groups).map (bridge R) ++ R.tokens.map (edge R)

def C : Edges (Port R) := R.inputs.map (fun i => (hub,target i))

def h : Port R → Nat
  | hub | left _ | center _ => 0
  | target i => atPort R i
  | right j => start R j
  | tip t => t.pos.val + 1

def question (A : Kit rank) := Problem A (D R) (C R) (h R)

theorem premise {Y : Type} (v : Port R → Y) :
    Equal (D R) v ↔ (∀ j, v (left j) = v (right j)) ∧
      (∀ t : R.Token, v (center t.row) = v (tip t)) := by
  simp [Equal,D,bridge,edge,Instance.tokens,or_imp,forall_and]

theorem conclusion {Y : Type} (v : Port R → Y) :
    Equal (C R) v ↔ ∀ i, v hub = v (target i) := by
  simp [Equal,C,Instance.inputs]

theorem size :
    (ports R).length = 1 + 2*(R.groups * R.capacity) + 3*R.groups + R.items ∧
    (D R).length = R.groups * (R.capacity+1) ∧
    (C R).length = R.groups * (R.capacity+1) := by
  simp only [ports,D,C,List.length_append,List.length_map,List.length_singleton,names_size,
    R.counts.1,R.counts.2.2.1,Nat.mul_succ]
  exact ⟨by omega,Nat.add_comm ..,trivial⟩

end Blocks

end JCA.PurePin

import JCA.Repeated.Request
import JCA.Moves

namespace JCA.Repeated
open Binary

variable {G H : Type} {L : Layout (G ⊕ Unit)} {k : Nat}

/-- The signature, supply of wrapper tags, rule set and base constant are
    independent of the goal terms. Rule i owns mode i+1. -/
structure Rules (L : Layout (G ⊕ Unit)) (k : Nat) where
  left : Fin k → Ground L
  right : Fin k → Ground L
  room : k < L.m
  binary : ∀ j, L.arity (.inr j) = 2
  base : Ground L

namespace Rules
variable (R : Rules L k)

/-- Reflexive transitive closure of directed ground rules in all contexts.
    We include simultaneous child reductions for convenience. -/
inductive Reach : Ground L → Ground L → Prop where
  | refl (u) : Reach u u
  | rule (i : Fin k) : Reach (R.left i) (R.right i)
  | trans {u v w} : Reach u v → Reach v w → Reach u w
  | node (g : G) {xs ys : Fin (rank L g) → Ground L} :
      (∀ j, Reach (xs j) (ys j)) → Reach (.node g xs) (.node g ys)

def Possible (s t : Source L H) :=
  ∃ d, R.Reach (fill d s) (fill d t)

def mode (i : Fin k) := i.val + 1

include R in
theorem lt_mode (i : Fin k) : mode i < L.m := Nat.lt_of_le_of_lt i.isLt R.room

end Rules

inductive Column (k : Nat) where
  | enter (i : Fin k)
  | leave (i : Fin k)
  | tail

abbrev Port (k : Nat) := Fin (k+k+1)

namespace Column

def index : Column k → Port k
  | .enter i => ⟨i.val,by omega⟩
  | .leave i => ⟨k+i.val,by omega⟩
  | .tail => ⟨k+k,by omega⟩

def ofIndex (j : Port k) : Column k :=
  if a : j.val < k then .enter ⟨j.val,a⟩ else
  if b : j.val < k+k then .leave ⟨j.val-k,by omega⟩ else .tail

@[simp] theorem roundtrip (c : Column k) : ofIndex c.index = c := by
  cases c with
  | enter i => simp [ofIndex,index,i.isLt]
  | leave i =>
    simp only [ofIndex,index,dif_neg (by omega : ¬ k + i.val < k),
      dif_pos (by omega : k + i.val < k+k)]
    congr 1; apply Fin.ext; dsimp; omega
  | tail => simp [ofIndex,index]

@[simp] theorem index_ofIndex (i : Port k) : (ofIndex i).index = i := by
  apply Fin.ext
  unfold ofIndex
  split
  · rfl
  · split <;> simp only [index] <;> omega

end Column

namespace Rules

variable (R : Rules L k)

/-- The left evaluation makes the first half of the directed change.
    The right evaluation makes the second half. The atom is shared. -/
def leftAt (goal : Raw) : Column k → Raw
  | .enter i => cut L (mode i) (R.left i)
  | .leave _ => .a
  | .tail => cell L () goal .a

def rightAt : Column k → Raw
  | .enter _ => .a
  | .leave i => cut L (mode i) (R.right i)
  | .tail => .a

def lcall (goal : Raw) (j : Port k) := R.leftAt goal (Column.ofIndex j)
def rcall (j : Port k) := R.rightAt (Column.ofIndex j)

@[simp] theorem lcall_index (goal : Raw) (c : Column k) :
    R.lcall goal c.index = R.leftAt goal c := by simp [lcall]

@[simp] theorem rcall_index (c : Column k) :
    R.rcall c.index = R.rightAt c := by simp [rcall]

theorem one_lcall {goal : Raw} (ok : One goal) (j : Port k) : One (R.lcall goal j) := by
  unfold lcall
  cases Column.ofIndex j <;> simp [leftAt,ok]

@[simp] theorem one_rcall (j : Port k) : One (R.rcall j) := by
  unfold rcall
  cases Column.ofIndex j <;> simp [rightAt]

/-- Use the same body in both evaluations. The right value is used as
    the tail on the left, so it need not be a separate unknown here. -/
def ListProof (start goal : Raw) :=
  ∃ body : Bin (Port k), One body ∧
    body.sub (R.lcall goal) = cell L () start (body.sub R.rcall)

def Encoded (s t : Source L H) :=
  ∃ d : H → Raw, (∀ x, One (d x)) ∧ R.ListProof (encode L d s) (encode L d t)

end Rules
end JCA.Repeated

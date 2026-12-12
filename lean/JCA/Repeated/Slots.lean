import JCA.Repeated.Ordinary

/- Changing the left sides of a source problem changes no template
   use. Slot types in the original compiler carry the problem as a
   parameter, so give the bijection explicitly. -/
namespace JCA.Repeated.Fixed
open Binary Binary.Problem

variable {G H I : Type} {L : Layout (G ⊕ I)} {R : Problem L H}

def changeLhs (R : Problem L H) (s : I → Source L H) : Problem L H := { R with lhs := s }

variable (s : I → Source L H)

def index (E : R.Index) : (changeLhs R s).Index where
  goals := E.goals
  data := E.data
  checks := E.checks

def back {i : I} : (changeLhs R s).Use i → R.Use i
  | .last => .last
  | .hyp k m d => .hyp k m d

def move {i : I} : R.Use i → (changeLhs R s).Use i
  | .last => .last
  | .hyp k m d => .hyp k m d

@[simp] theorem move_back {i : I} (x : (changeLhs R s).Use i) : move s (back s x) = x := by
  cases x <;> rfl

@[simp] theorem back_move {i : I} (x : R.Use i) : back s (move s x) = x := by
  cases x <;> rfl

def slot (x : (changeLhs R s).Slot) : R.Slot := ⟨x.owner,back s x.edge,x.patch⟩

def newSlot (x : R.Slot) : (changeLhs R s).Slot := ⟨x.owner,move s x.edge,x.patch⟩

@[simp] theorem slot_new (x : R.Slot) : slot s (newSlot s x) = x := by simp [slot,newSlot]

@[simp] theorem new_slot (x : (changeLhs R s).Slot) : newSlot s (slot s x) = x := by
  simp [slot,newSlot]

def rename : (changeLhs R s).Var → R.Var := Sum.map id (slot s)
def inverse : R.Var → (changeLhs R s).Var := Sum.map id (newSlot s)

@[simp] theorem rename_inverse (x : R.Var) : rename s (inverse s x) = x := by
  cases x <;> simp [inverse,rename]

@[simp] theorem inverse_rename (x : (changeLhs R s).Var) : inverse s (rename s x) = x := by
  cases x <;> simp [inverse,rename]

def edge (e : (changeLhs R s).Edge) : R.Edge := ⟨e.1,back s e.2⟩

theorem edge_inj (x y : (changeLhs R s).Edge) (eq : edge s x = edge s y) : x = y := by
  let f := fun e : R.Edge => (⟨e.1,move s e.2⟩ : (changeLhs R s).Edge)
  simpa only [f,edge,move_back] using congrArg f eq

variable (D : R.Plan) (E : R.Index)

def plan : (changeLhs R s).Plan where
  listing := D.listing
  exactList := by
    intro j c
    rw [D.exactList]
    cases c <;> rfl
  identifier e := D.identifier (edge s e)
  injective h := edge_inj s _ _ (D.injective h)
  single _ := D.single _

theorem value (b : Bool) (θ : R.Var → Raw) (x : (changeLhs R s).Slot) :
    (plan s D).value b (tupleOf (θ ∘ rename s)) x = D.value b (tupleOf θ) (slot s x) := by
  obtain ⟨_,u,_⟩ := x
  cases u <;> rfl

theorem same_premise (b : Bool) (θ : R.Var → Raw) :
    Satisfies (E.equations D b).premise θ ↔
    Satisfies ((index s E).equations (plan s D) b).premise (θ ∘ rename s) := by
  rw [E.premise_iff,Index.premise_iff]
  constructor
  · intro h x
    rw [value]
    exact h (slot s x)
  · intro h x
    have hx := h (newSlot s x)
    rw [value] at hx
    change θ (.inr (slot s (newSlot s x))) = _ at hx
    rw [slot_new] at hx
    exact hx

end JCA.Repeated.Fixed

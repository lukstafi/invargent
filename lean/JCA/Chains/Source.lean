import JCA.BinarySignature

/- FSCD lem:chains and Appendix A. An original term is a binary tree
   whose leaves name constants or variables. Hypotheses are ground. -/
namespace JCA.Chains

inductive Data (C : Type) where
  | leaf (c : C)
  | fork (l r : Data C)
  deriving DecidableEq

abbrev Term (C X : Type) := Data (C ⊕ X)
abbrev Hyp (C : Type) := Data C × Data C

variable {I C X : Type}

def value (d : X → Data C) : Term C X → Data C
  | .leaf (.inl c) => .leaf c
  | .leaf (.inr x) => d x
  | .fork l r => .fork (value d l) (value d r)

/-- Least congruence containing the ground equations. -/
inductive Equates (H : List (Hyp C)) : Data C → Data C → Prop where
  | refl (t) : Equates H t t
  | symm {s t} : Equates H s t → Equates H t s
  | trans {s t u} : Equates H s t → Equates H t u → Equates H s u
  | hyp (e) : e ∈ H → Equates H e.1 e.2
  | fork {l r l' r'} : Equates H l l' → Equates H r r' →
      Equates H (.fork l r) (.fork l' r')

structure System (I C X : Type) where
  goals : Binary.Cover I
  constants : Binary.Cover C
  variables : Binary.Cover X
  base : C
  rules : I → List (Hyp C)
  lhs : I → Term C X
  rhs : I → Term C X

def System.Solves (R : System I C X) (d : X → Data C) :=
  ∀ i, Equates (R.rules i) (value d (R.lhs i)) (value d (R.rhs i))

/-- A vacuous goal can serve as the reference colour even in the
    empty system. For a nonempty system any original goal will do. -/
def System.augment (R : System I C X) : System (Option I) C X where
  goals := ⟨none :: R.goals.items.map some, by
    rintro (_|i)
    · exact .head _
    · exact .tail _ (List.mem_map.mpr ⟨i,R.goals.complete i,rfl⟩)⟩
  constants := R.constants
  variables := R.variables
  base := R.base
  rules := fun i => Option.elim i [] R.rules
  lhs := fun i => Option.elim i (.leaf (.inl R.base)) R.lhs
  rhs := fun i => Option.elim i (.leaf (.inl R.base)) R.rhs

theorem System.augment_iff (R : System I C X) (d : X → Data C) :
    R.augment.Solves d ↔ R.Solves d := by
  constructor
  · intro h i; exact h (some i)
  · intro h i
    cases i with
    | none => exact .refl _
    | some i => exact h i

/-- Binary constructors for both the original symbol and tuple cells,
    with fresh names for cells and the empty tuple. -/
inductive Letter (I C : Type) where
  | atom (i : I) (c : C)
  | fork
  | cell
  | nil
  deriving DecidableEq

def arity : Letter I C → Nat
  | .atom _ _ | .nil => 0
  | .fork | .cell => 2

abbrev Open (I C Y : Type) := Pattern (arity (I := I) (C := C)) Y
abbrev Closed (I C : Type) := Open I C Empty

variable {Y Z : Type}

def atom (i : I) (c : C) : Open I C Y := .node (.atom i c) (fun j => nomatch j)
def nil : Open I C Y := .node .nil (fun j => nomatch j)
def fork (l r : Open I C Y) : Open I C Y :=
  .node .fork (fun j => if j.val = 0 then l else r)
def cell (l r : Open I C Y) : Open I C Y :=
  .node .cell (fun j => if j.val = 0 then l else r)

def pack : List (Open I C Y) → Open I C Y
  | [] => nil
  | a :: ts => cell a (pack ts)

def copy (i : I) : Data C → Closed I C
  | .leaf c => atom i c
  | .fork l r => fork (copy i l) (copy i r)

def paint (i : I) : Term C X → Open I C (I × X)
  | .leaf (.inl c) => atom i c
  | .leaf (.inr x) => .hole (i,x)
  | .fork l r => fork (paint i l) (paint i r)

@[simp] theorem sub_atom (σ : Y → Open I C Z) (i : I) (c : C) :
    (atom i c).sub σ = atom i c := by
  rw [atom, Pattern.sub, atom]
  congr 1; funext j; exact nomatch j

@[simp] theorem sub_nil (σ : Y → Open I C Z) : nil.sub σ = nil := by
  rw [nil, Pattern.sub, nil]
  congr 1; funext j; exact nomatch j

@[simp] theorem sub_fork (σ : Y → Open I C Z) (l r : Open I C Y) :
    (fork l r).sub σ = fork (l.sub σ) (r.sub σ) := by
  rw [fork, Pattern.sub, fork]
  congr 1; funext j; split <;> rfl

@[simp] theorem sub_cell (σ : Y → Open I C Z) (l r : Open I C Y) :
    (cell l r).sub σ = cell (l.sub σ) (r.sub σ) := by
  rw [cell, Pattern.sub, cell]
  congr 1; funext j; split <;> rfl

@[simp] theorem sub_pack (σ : Y → Open I C Z) (xs : List (Open I C Y)) :
    (pack xs).sub σ = pack (xs.map (Pattern.sub σ)) := by
  induction xs <;> simp_all [pack]

def copies (d : X → Data C) (p : I × X) := copy p.1 (d p.2)

@[simp] theorem sub_paint (d : X → Data C) (i : I) (t : Term C X) :
    (paint i t).sub (copies d) = copy i (value d t) := by
  induction t with
  | leaf s => cases s <;> simp [paint, value, Pattern.sub, copy, copies]
  | fork l r hl hr => simp [paint, value, copy, hl, hr]

end JCA.Chains

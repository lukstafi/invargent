import JCA.Instance.Enumeration
import JCA.Instance.Equations
import JCA.Moves

namespace JCA.Binary.Problem
open BinaryJCA.OneConstant JCA.BinaryMarker

variable {G I H X : Type} {L : Layout (G ⊕ I)} {R : Problem L H}

def Tuple.flat (p : R.Tuple X) : R.Var → Bin X := Sum.elim p.coord p.slot

def tupleOf (θ : R.Var → Bin X) : R.Tuple X where
  coord c := θ (.inl c)
  slot s := θ (.inr s)

@[simp] theorem tupleOf_flat (p : R.Tuple X) : tupleOf p.flat = p := rfl

@[simp] theorem flat_tupleOf (θ : R.Var → Bin X) : (tupleOf θ).flat = θ := by
  funext v; cases v <;> rfl

theorem Tuple.single_iff (p : R.Tuple X) : (∀ v, One (p.flat v)) ↔ p.Single := by
  constructor
  · exact fun h => ⟨fun c => h (.inl c), fun s => h (.inr s)⟩
  · rintro h (c | s)
    · exact h.1 c
    · exact h.2 s

theorem Tuple.read (p : R.Tuple X) (θ : X → Raw) :
    tupleOf (Binary.read p.flat θ) = p.subst θ := rfl

/-- Arguments that are still variables are interpreted as holes. -/
def symbolic (R : Problem L H) : R.Tuple R.Var := tupleOf (fun x => .hole x)

theorem symbolic_one : R.symbolic.Single := ⟨fun _ => trivial,fun _ => trivial⟩

theorem symbolic_sub (θ : R.Var → Raw) : R.symbolic.subst θ = tupleOf θ := rfl

def Use.openTail {i : I} (d : H → Bin X) : R.Use i → Bin X
  | .hyp k _ b => constTree (cut L (k+1) (if b then R.right k else R.left k))
  | .last => suffix L 1 (.inr i) [encode L d (R.rhs i), .a]

theorem Use.openTail_sub {i : I} (u : R.Use i) (d : H → Bin X) (θ : X → Raw) :
    (u.openTail d).sub θ = u.tail (fun x => (d x).sub θ) := by
  cases u <;> simp [openTail, tail, suffix_sub, encode_sub, BinaryJCA.Tree.sub]

theorem Use.openTail_one {i : I} (u : R.Use i) {d : H → Bin X} (data : ∀ x, One (d x)) :
    One (u.openTail d) := by
  cases u <;> simp [openTail, one_encode data]

namespace Plan
variable (D : R.Plan)

def openMark (A : R.Tuple X) (s : R.Slot) : Bin X :=
  mark (constTree (D.identifier s.edgeId)) (pack ((D.listing s.owner).map A.coord))

theorem openMark_sub (A : R.Tuple X) (s : R.Slot) (θ : X → Raw) :
    (D.openMark A s).sub θ = mark (D.identifier s.edgeId) (D.payload (A.subst θ) s.owner) := by
  simp [openMark, mark, generator, BinaryJCA.Tree.sub, pack_sub, payload, Tuple.subst, Function.comp_def]

theorem openMark_one {A : R.Tuple X} (ok : A.Single) (s : R.Slot) :
    One (D.openMark A s) := by
  rw [openMark, one_mark, one_const, one_pack]
  refine ⟨D.single _, ?_⟩
  intro x mem
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp mem
  exact ok.1 c

/-- The right side of a premise equation is either the atom, a bare
    marker, or the template with its editable leaf replaced by a marker. -/
def openValue (row : Bool) (A : R.Tuple X) (s : R.Slot) : Bin X :=
  if R.group s.owner = row then .a
  else if s.patch then patched s.edge.mode [s.edge.openTail A.inputs] (D.openMark A s)
  else D.openMark A s

theorem openValue_sub (row : Bool) (A : R.Tuple X) (s : R.Slot) (θ : X → Raw) :
    (D.openValue row A s).sub θ = D.value row (A.subst θ) s := by
  unfold openValue value Slot.other
  split
  · rfl
  · split
    · rw [patch_sub, Use.openTail_sub, openMark_sub]; rfl
    · exact D.openMark_sub _ _ _

theorem openValue_one (row : Bool) {A : R.Tuple X} (ok : A.Single) (s : R.Slot) :
    One (D.openValue row A s) := by
  have leaf := D.openMark_one ok s
  have tail := s.edge.openTail_one (d := A.inputs) (fun x => ok.1 (.inl x))
  unfold openValue
  split
  · trivial
  · split <;> simp [leaf,tail]

def premiseEq (row : Bool) (s : R.Slot) : Eqn R.Var :=
  (.hole (.inr s), D.openValue row R.symbolic s)

theorem premiseEq_one (row : Bool) (s : R.Slot) :
    One (D.premiseEq row s).1 ∧ One (D.premiseEq row s).2 :=
  ⟨trivial,D.openValue_one row symbolic_one s⟩

end Plan

def conclusionEq (R : Problem L H) (row : Bool) (i : I) : Eqn R.Var :=
  let A := R.symbolic
  (A.proofAt i true,
    if R.group i = row then cell L i (encode L A.inputs (R.lhs i)) (A.proofAt i false)
    else A.proofAt i false)

theorem conclusionEq_one (row : Bool) (i : I) :
    One (R.conclusionEq row i).1 ∧ One (R.conclusionEq row i).2 := by
  refine ⟨trivial,?_⟩
  simp only [conclusionEq]
  split
  · rw [one_cell]
    exact ⟨one_encode (d := R.symbolic.inputs) (fun _ => trivial) _, trivial⟩
  · trivial

end JCA.Binary.Problem

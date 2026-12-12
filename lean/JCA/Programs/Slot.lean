import JCA.Programs.Replays

namespace JCA.Programs.Replays.Slot
open Pattern

inductive Var
  | q | y | z | u

inductive Field
  | b | c | t

def D : Bool → Constraint rank Var
  | false => [⟨hole .q,atom false⟩]
  | true => [⟨hole .q,fork true (hole .y) (hole .z)⟩]

/-- The sole change in slot_unsolvable is the second consumer's
    requirement y = z in place of y = u. -/
def C (bad : Bool) : Bool → Constraint rank Var
  | false => [⟨hole .y,fork false (atom false) (hole .z)⟩]
  | true => [⟨hole .y,hole (if bad then .z else .u)⟩]

def P (bad : Bool) : Program rank Var where
  xs := ⟨[.q,.y,.z,.u],by intro v; cases v <;> simp,by simp⟩
  β _ := Field
  γ _ := Bool
  beta _ := ⟨[.b,.c,.t],by intro v; cases v <;> simp,by simp⟩
  gamma _ := Core.binary
  K i
    | .q => if i then fork true (hole .b) (hole .c) else atom false
    | .y => hole .b
    | .z => hole .c
    | .u => hole .t
  U i
    | .b => if i then hole false else fork false (atom false) (hole false)
    | .c => hole (i && !bad)
    | .t => hole (!i || bad)

variable (bad : Bool)
abbrev A := a (P bad) false
abbrev F := f (P bad) false (A bad)
abbrev M := f (P bad) true

@[simp] theorem d₁ (g : (P bad).Indices) :
    Holds ((P bad).embed D false) g ↔ g .q = A bad := by
  simp [Program.embed,D,Holds,Branching.Frames.translate,Branching.Frames.eqn,A]

@[simp] theorem d₂ (g : (P bad).Indices) :
    Holds ((P bad).embed D true) g ↔ g .q = M bad (g .y) (g .z) := by
  simp [Program.embed,D,Holds,Branching.Frames.translate,Branching.Frames.eqn,M]

@[simp] theorem c₁ (g : (P bad).Indices) :
    Holds ((P bad).embed (C bad) false) g ↔ g .y = F bad (g .z) := by
  simp [Program.embed,C,Holds,Branching.Frames.translate,Branching.Frames.eqn,F,A]

@[simp] theorem c₂ (g : (P bad).Indices) :
    Holds ((P bad).embed (C bad) true) g ↔ g .y = g (if bad then .z else .u) := by
  simp [Program.embed,C,Holds,Branching.Frames.translate,Branching.Frames.eqn]

theorem K₁ (b : Field → (P bad).Ty) : (P bad).introIndices false b .q = A bad :=
  atom_eval _ _ _

theorem K₂ (b : Field → (P bad).Ty) :
    (P bad).introIndices true b .q = M bad (b .b) (b .c) := by
  change ((P bad).extend.term (fork true (hole Field.b) (hole Field.c))).eval b = _
  simp [M]

theorem U₁ (v : Bool → (P bad).Ty) :
    (P bad).useIndices false v .b = F bad (v false) := by
  change ((P bad).extend.term (fork false (atom false) (hole false))).eval v = _
  simp [A,F]

def compiled : Compiles (P bad) D (C bad) where
  copy
    | false,false => Field.c
    | false,true => Field.t
    | true,false => Field.b
    | true,true => if bad then Field.t else Field.c
  guard i g := by
    let b : Field → (P bad).Ty
      | .b => g .y
      | .c => g .z
      | .t => g .u
    cases i
    · rw [d₁]
      constructor
      · intro h
        refine ⟨b,?_⟩
        funext v
        cases v <;> first | rfl | exact (K₁ bad b).trans h.symm
      · rintro ⟨b,rfl⟩; exact K₁ _ _
    · rw [d₂]
      constructor
      · intro h
        refine ⟨b,?_⟩
        funext v
        cases v <;> first | rfl | exact (K₂ bad b).trans h.symm
      · rintro ⟨b,rfl⟩; exact K₂ _ _
  use i b := by
    cases i
    · rw [c₁]
      change b Field.b = F bad (b Field.c) ↔ _
      constructor
      · intro h
        let c := fun i : Bool => if i then b Field.t else b Field.c
        refine ⟨c,?_⟩
        funext v
        rcases v with _|_|_ <;> first | rfl | exact (U₁ bad c).trans h.symm
      · rintro ⟨v,rfl⟩; exact U₁ _ _
    · rw [c₂]
      constructor
      · intro h
        refine ⟨fun k : Bool => if k then b (if bad then Field.t else Field.c) else b Field.b,?_⟩
        funext v
        cases bad <;> rcases v with _|_|_ <;> first | rfl | exact h
      · rintro ⟨v,rfl⟩
        cases bad <;> rfl
  residual i c y := by cases i <;> cases bad <;> rcases y with _|_ <;> rfl

end JCA.Programs.Replays.Slot

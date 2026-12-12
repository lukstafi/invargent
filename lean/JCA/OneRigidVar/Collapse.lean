import JCA.OneRigidVar.Converse
import JCA.OneRigidVar.Solver

/- Exact expressive power and normal form for a single variable. -/
namespace JCA.OneRigidVar
open Chains TreeTest

variable {I C X : Type}

def Recognizer.asGoal (L : Recognizer C) (base : C) (t : Term C X) : Goal C X :=
  letI := L.eq
  Anchor.equation L.machine base L.accept t

theorem Recognizer.asGoal_iff (L : Recognizer C) (base : C)
    (t : Term C X) (d : X → Data C) :
    (L.asGoal base t).Holds d ↔ L.accepts (value d t) :=
  letI := L.eq
  Anchor.equation_iff L.machine base L.accept t d

def Regular (F : Data C → Prop) :=
  ∃ L : Recognizer C, ∀ x, L.accepts x ↔ F x

def Definable (F : Data C → Prop) :=
  ∃ G : Goal C Unit, ∀ x, G.Holds (fun _ => x) ↔ F x

def Linear (F : Data C → Prop) :=
  ∃ H : List (Hyp C), ∃ a b : Data C, a ≠ b ∧
    ∀ x, Equates H (.fork a x) (.fork b x) ↔ F x

theorem linear_of_regular (base : C) {F : Data C → Prop} (h : Regular F) : Linear F := by
  obtain ⟨L,h⟩ := h
  letI := L.eq
  let M := Anchor.extend L.machine base L.accept
  refine ⟨M.rules,_,_,Anchor.distinct L.machine base,fun x => ?_⟩
  exact (M.equates_iff _ _).trans ((Anchor.match_iff L.machine base L.accept x).trans (h x))

theorem definable_of_linear {F : Data C → Prop} (h : Linear F) : Definable F := by
  obtain ⟨H,a,b,_,h⟩ := h
  let x : Term C Unit := .leaf (.inr ())
  refine ⟨⟨H,Anchor.wrap a x,Anchor.wrap b x⟩,fun t => ?_⟩
  simpa only [Goal.Holds,Anchor.wrap,x,value,value_literal] using h t

variable [DecidableEq C]

theorem regular_of_definable (constants : Binary.Cover C) (base : C)
    {F : Data C → Prop} (h : Definable F) : Regular F := by
  obtain ⟨G,h⟩ := h
  exact ⟨goal constants base G.rules G.lhs G.rhs,
    fun t => (goal_iff constants base G.rules G.lhs G.rhs t).trans (h t)⟩

/-- One rigid equation defines exactly a regular tree language. -/
theorem regular_iff (constants : Binary.Cover C) (base : C) (F : Data C → Prop) :
    Regular F ↔ Definable F :=
  ⟨fun h => definable_of_linear (linear_of_regular base h),
    regular_of_definable constants base⟩

/-- A single occurrence in each right child suffices. The two left
    children are distinct ground trees over the original alphabet. -/
theorem linear_iff (constants : Binary.Cover C) (base : C) (F : Data C → Prop) :
    Linear F ↔ Regular F :=
  ⟨fun h => regular_of_definable constants base (definable_of_linear h),
    linear_of_regular base⟩

variable (P : System I C Unit)

/-- Collapse arbitrary many simultaneous goals into one linear goal.
    The product of local state spaces can be exponentially large. -/
def collapse : Goal C Unit := (recognize P).asGoal P.base (.leaf (.inr ()))

theorem collapse_iff (d : Unit → Data C) : (collapse P).Holds d ↔ P.Solves d := by
  rw [collapse,Recognizer.asGoal_iff]
  exact recognize_iff P (d ())

theorem linear_system : Linear (fun t => P.Solves (fun _ => t)) :=
  linear_of_regular P.base ⟨recognize P,recognize_iff P⟩

end JCA.OneRigidVar

import JCA.LinearExamples.Question
import JCA.Constants.Base

namespace JCA.FixedSamples
open Pattern Constants Restricted

variable {S X B : Type} {rank : S → Nat}

def label : Tree rank → S
  | .node a _ => a

@[simp] theorem label_atom (s : S) (h : rank s = 0) : label (atom s h) = s := rfl

theorem reify (only : ∀ s, rank s = 0) (t : Tree rank) : atom (label t) (only _) = t := by
  cases t with
  | node a f =>
    rw [label]
    unfold atom
    congr 1
    funext i
    exact False.elim (by have := only a; have := i.isLt; omega)

theorem label_eq (only : ∀ s, rank s = 0) {x y : Tree rank} :
    label x = label y ↔ x = y := by
  constructor
  · intro h
    conv => lhs; rw [← reify only x]
    conv => rhs; rw [← reify only y]
    exact congrArg (fun a => atom a (only a)) h
  · exact congrArg label

def accepts [DecidableEq S] : Pattern rank B → S → Bool
  | .hole _, _ => true
  | .node a _, s => decide (s = a)

theorem accepts_iff [DecidableEq S] (only : ∀ s, rank s = 0)
    (p : Pattern rank B) (t : Tree rank) :
    accepts p (label t) ↔ Sees p t := by
  cases p with
  | hole => simp [accepts,Sees]
  | node a f =>
    rw [accepts,decide_eq_true_eq,Sees]
    constructor
    · intro h
      cases t with
      | node b g =>
        obtain rfl : b = a := h
        exact ⟨g,rfl,fun i => False.elim (by have := only b; have := i.isLt; omega)⟩
    · rintro ⟨g,rfl,_⟩
      rfl

abbrev Point (X S : Type) := X ⊕ S
abbrev Links (A : Type) := List (A × A)

def point : Pattern rank X → Point X S
  | .hole i => .inl i
  | .node a _ => .inr a

def links (D : Constraint rank X) : Links (Point X S) :=
  D.map fun e => (point e.lhs,point e.rhs)

def extend (g : X → Tree rank) : Point X S → S := Sum.elim (label ∘ g) id

@[simp] theorem at_point (p : Pattern rank X) (g : X → Tree rank) :
    extend g (point p) = label (p.eval g) := by cases p <;> rfl

def Agrees {A Y : Type} (E : Links A) (f : A → Y) := ∀ e ∈ E, f e.1 = f e.2

theorem holds_iff (only : ∀ s, rank s = 0) (D : Constraint rank X) (g : X → Tree rank) :
    Holds D g ↔ Agrees (links D) (extend g) := by
  simp [Agrees,Holds,links,label_eq only]

theorem agrees_append {A Y : Type} (D C : Links A) (f : A → Y) :
    Agrees (D ++ C) f ↔ Agrees D f ∧ Agrees C f := by
  simp only [Agrees,List.forall_mem_append]

end JCA.FixedSamples

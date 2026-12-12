import Std

/- The source of the word reduction in FSCD's monadic lower bound. -/
namespace JCA.Words

abbrev Expr (A X : Type) := List (A ⊕ X)
abbrev System (A X : Type) := List (Expr A X × Expr A X)

variable {A X : Type}

def eval (σ : X → List A) (e : Expr A X) : List A :=
  e.flatMap (Sum.elim (fun a => [a]) σ)

def Satisfies (σ : X → List A) (es : System A X) : Prop :=
  ∀ e ∈ es, eval σ e.1 = eval σ e.2

def Solvable (es : System A X) := ∃ σ, Satisfies σ es

@[simp] theorem eval_nil (σ : X → List A) : eval σ [] = [] := rfl

@[simp] theorem eval_letter (σ : X → List A) (a : A) (e : Expr A X) :
    eval σ (.inl a :: e) = a :: eval σ e := rfl

@[simp] theorem eval_var (σ : X → List A) (x : X) (e : Expr A X) :
    eval σ (.inr x :: e) = σ x ++ eval σ e := rfl

@[simp] theorem eval_append (σ : X → List A) (e f : Expr A X) :
    eval σ (e ++ f) = eval σ e ++ eval σ f := List.flatMap_append

/-- A suffix can be empty, begin with a letter, or begin with a word
    unknown. A copy tests equality of two completed sides. -/
inductive Gate (A X : Type) where
  | unit (x : X)
  | letter (a : A) (x y : X)
  | product (x y z : X)
  | copy (x y : X)
deriving DecidableEq, Repr

namespace Gate

def Holds (σ : X → List A) : Gate A X → Prop
  | .unit x => σ x = []
  | .letter a x y => a :: σ x = σ y
  | .product x y z => σ x ++ σ y = σ z
  | .copy x y => σ x = σ y

def All (σ : X → List A) (gs : List (Gate A X)) :=
  ∀ g ∈ gs, Holds σ g

def Feasible (gs : List (Gate A X)) := ∃ σ, All σ gs

@[simp] theorem all_append (σ : X → List A) (gs hs : List (Gate A X)) :
    All σ (gs ++ hs) ↔ All σ gs ∧ All σ hs := by simp only [All,List.forall_mem_append]

@[simp] theorem all_cons (σ : X → List A) (g : Gate A X) (gs : List (Gate A X)) :
    All σ (g :: gs) ↔ Holds σ g ∧ All σ gs := by simp [All,List.forall_mem_cons]

def names : Gate A X → List X
  | .unit x => [x]
  | .letter _ x y | .copy x y => [x,y]
  | .product x y z => [x,y,z]

end Gate
end JCA.Words

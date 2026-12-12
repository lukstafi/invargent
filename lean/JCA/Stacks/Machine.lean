import JCA.Stacks.Codec

namespace JCA.Stacks

inductive Op (A : Type)
  | stay
  | empty
  | push (a : A)
  | pop (a : A)
  deriving DecidableEq, Repr

/-- False chooses the left stack and true chooses the right. The head
    of a list is its top. Several edges may have the same source. -/
structure Edge (Q A : Type) where
  src : Q
  tgt : Q
  side : Bool
  op : Op A
  deriving DecidableEq, Repr

structure Config (Q A : Type) where
  state : Q
  left : List A
  right : List A
  deriving DecidableEq, Repr

variable {Q A : Type}

def Op.Step : Op A → List A → List A → Prop
  | .stay, xs, ys => ys = xs
  | .empty, xs, ys => xs = [] ∧ ys = []
  | .push a, xs, ys => ys = a::xs
  | .pop a, xs, ys => xs = a::ys

def atSide : Bool → Q → List A → List A → Config Q A
  | false, q, xs, ys => ⟨q,xs,ys⟩
  | true, q, xs, ys => ⟨q,ys,xs⟩

def Edge.Step (e : Edge Q A) (x y : Config Q A) :=
  ∃ xs ys t, x = atSide e.side e.src xs t ∧ y = atSide e.side e.tgt ys t ∧ e.op.Step xs ys

def Step (M : List (Edge Q A)) (x y : Config Q A) := ∃ e ∈ M, e.Step x y

inductive Run (M : List (Edge Q A)) : Config Q A → Config Q A → Prop where
  | refl (x) : Run M x x
  | cons {x y z} : Step M x y → Run M y z → Run M x z

variable {M : List (Edge Q A)} {x y z : Config Q A}

theorem Run.trans (h : Run M x y) (k : Run M y z) : Run M x z := by
  induction h with
  | refl => exact k
  | cons one _ ih => exact .cons one (ih k)

theorem Run.apply (r : Run M x y) (h : Step M y z) : Run M x z :=
  r.trans (.cons h (.refl _))

theorem step {e : Edge Q A} (h : e ∈ M) {xs ys : List A} (t : List A)
    (op : e.op.Step xs ys) :
    Step M (atSide e.side e.src xs t) (atSide e.side e.tgt ys t) :=
  ⟨e,h,xs,ys,t,rfl,rfl,op⟩

end JCA.Stacks

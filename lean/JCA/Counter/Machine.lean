import JCA.Chains.Source

namespace JCA.Counter
variable {S : Type}

inductive Move where
  | stay | inc | dec | zero
  deriving DecidableEq, Repr

def Move.Step : Move → Nat → Nat → Prop
  | .stay, n, m => m = n
  | .inc, n, m => m = n+1
  | .dec, n, m => n = m+1
  | .zero, n, m => n = 0 ∧ m = 0

structure Edge (S : Type) where
  src : S
  tgt : S
  a : Move
  b : Move
  c : Move
  deriving DecidableEq, Repr

structure Config (S : Type) where
  state : S
  a : Nat
  b : Nat
  c : Nat
  deriving DecidableEq, Repr

def Edge.Step (e : Edge S) (x y : Config S) :=
  x.state = e.src ∧ y.state = e.tgt ∧ e.a.Step x.a y.a ∧ e.b.Step x.b y.b ∧ e.c.Step x.c y.c

def Step (M : List (Edge S)) (x y : Config S) := ∃ e ∈ M, e.Step x y

inductive Run (M : List (Edge S)) : Config S → Config S → Prop where
  | refl (x) : Run M x x
  | cons {x y z} : Step M x y → Run M y z → Run M x z

theorem Run.trans {M : List (Edge S)} {x y z : Config S}
    (h : Run M x y) (k : Run M y z) : Run M x z := by
  induction h with
  | refl => exact k
  | cons s _ ih => exact .cons s (ih k)

end JCA.Counter

import JCA.Words.Normalize

namespace JCA.Words

abbrev CNF (B : Type) := List (List (B × Bool))

structure Guard (A X B : Type) where
  cond : B × Bool
  lhs : Expr A X
  rhs : Expr A X
deriving DecidableEq, Repr

variable {A X B : Type}

def guardSymbols (gs : List (Guard A X B)) := (gs.map fun g => g.lhs.length + g.rhs.length).sum

def Allowed (v : B → Bool) (cs : CNF B) := ∀ c ∈ cs, ∃ l ∈ c, v l.1 = l.2

def Guard.Holds (σ : X → List A) (v : B → Bool) (g : Guard A X B) :=
  v g.cond.1 = g.cond.2 → eval σ g.lhs = eval σ g.rhs

def Guarded (σ : X → List A) (v : B → Bool) (cs : CNF B)
    (gs : List (Guard A X B)) (es : System A X) :=
  Allowed v cs ∧ (∀ g ∈ gs, g.Holds σ v) ∧ Satisfies σ es

/-- A common suffix and two remainders witness an enabled equation.
    Duplicate guards and clauses can share these names. -/
inductive GuardVar (A X B : Type) where
  | original (x : X)
  | bit (l : B × Bool)
  | flip (l : B × Bool)
  | slack (c : List (B × Bool))
  | common (g : Guard A X B)
  | rest (g : Guard A X B) (side : Bool)
deriving DecidableEq, Repr

namespace Switch
open GuardVar
variable (a b : A)

/-- Lift an unguarded expression to the larger space of names. -/
def lift (e : Expr A X) : Expr A (GuardVar A X B) :=
  e.map (Sum.map id original)

def plain (es : System A X) : System A (GuardVar A X B) :=
  es.map fun p => (lift p.1,lift p.2)

/-- The word for l and its complement concatenate to ab in both
    orders. When l is true the flipped word is ba. -/
def check (l : B × Bool) : System A (GuardVar A X B) :=
  let u := Sum.inr (bit l)
  let v := Sum.inr (bit (l.1,!l.2))
  [([u,v],[.inl a,.inl b]),([v,u],[.inl a,.inl b]),
    ([u,.inl a],[.inl a,.inr (flip l)])]

def clause (c : List (B × Bool)) : System A (GuardVar A X B) :=
  c.flatMap (check a b) ++
    [(c.map fun l => .inr (bit l),[.inl a,.inl b,.inr (slack c)])]

/-- Each remainder must commute with the selected word and its flip.
    Distinct initial letters force an enabled remainder to be empty. -/
def part (g : Guard A X B) (side : Bool) (e : Expr A X) : System A (GuardVar A X B) :=
  let x := Sum.inr (rest g side)
  let p := Sum.inr (bit g.cond)
  let q := Sum.inr (flip g.cond)
  [(lift e,[x,.inr (common g)]),([x,p],[p,x]),([x,q],[q,x])]

def row (g : Guard A X B) :=
  check a b g.cond ++ part g false g.lhs ++ part g true g.rhs

end Switch

def guardSystem (a b : A) (cs : CNF B) (gs : List (Guard A X B)) (es : System A X) :
    System A (GuardVar A X B) :=
  cs.flatMap (Switch.clause a b) ++ gs.flatMap (Switch.row a b) ++ Switch.plain es

end JCA.Words

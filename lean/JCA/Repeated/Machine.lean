import JCA.Repeated.Shift

/- A fixed machine with two natural number counters. A command can
   increment, decrement, preserve, or require zero on each counter.
   Its finite control can branch by including several commands. -/
namespace JCA.Repeated
open History History.T Binary

inductive Act where
  | hold
  | inc
  | dec
  | zero
  deriving DecidableEq

def Act.Allows (a : Act) (n : Nat) := a = .zero → n = 0

/-- Store the smaller of the counter values. A decrement contributes
    one on the left. An increment contributes one on the right. -/
def Act.extra : Act → Bool → Nat
  | .dec, false | .inc, true => 1
  | _, _ => 0

structure Config (Q : Type) where
  state : Q
  left : Nat
  right : Nat
  deriving DecidableEq

structure Command (Q : Type) where
  source : Q
  target : Q
  left : Act
  right : Act
  deriving DecidableEq

variable {Q : Type}

def Command.atSide (c : Command Q) (n m : Nat) (b : Bool) : Config Q :=
  ⟨if b then c.target else c.source,n + c.left.extra b,m + c.right.extra b⟩

def Command.Enabled (c : Command Q) (n m : Nat) :=
  c.left.Allows n ∧ c.right.Allows m

structure Machine (Q : Type) where
  code : List (Command Q)
  stop : Config Q

namespace Machine
variable (M : Machine Q)

inductive Runs : Config Q → Prop
  | done : Runs M.stop
  | step {c : Command Q} {n m : Nat} : c ∈ M.code → c.Enabled n m →
      Runs (c.atSide n m true) → Runs (c.atSide n m false)

inductive Glyph (k : Nat) where
  | tick
  | tip (op : Act)
  | event (i : Fin k)
  | last
  deriving DecidableEq

inductive State (k : Nat) where
  | tick
  | count (op : Act)
  | event (i : Fin k)
  | expect (op : Act)
  | move
  | list
  | bad
  deriving DecidableEq

inductive Visible (Q : Type) where
  | tick
  | zero
  | control (q : Q)
  | last
  deriving DecidableEq

def actions : Cover Act :=
  ⟨[.hold,.inc,.dec,.zero],fun i => by cases i <;> simp⟩

def glyphs (k : Nat) : Cover (Glyph k) where
  items := [.tick,.last] ++ actions.items.map .tip ++ (Certificate.names k).map .event
  complete x := by cases x <;> simp [actions.complete]

def states (k : Nat) : Cover (State k) where
  items := [.tick,.move,.list,.bad] ++ actions.items.map .count ++ actions.items.map .expect ++
      (Certificate.names k).map .event
  complete x := by cases x <;> simp [actions.complete]

def visible (qs : Cover Q) : Cover (Visible Q) where
  items := [.tick,.zero,.last] ++ qs.items.map .control
  complete x := by cases x <;> simp [qs.complete]

abbrev G := Glyph M.code.length
abbrev Check := State M.code.length

def tally : Nat → T (Visible Q)
  | 0 => atom .zero
  | n+1 => pair (atom .tick) (tally n)

def showConfig (v : Config Q) :=
  pair (pair (atom (Visible.control v.state)) (tally v.left)) (tally v.right)

theorem tally_inj {n m : Nat} (eq : tally (Q := Q) n = tally m) : n = m := by
  induction n generalizing m with
  | zero => cases m <;> simp_all [tally]
  | succ n ih =>
    cases m with
    | zero => contradiction
    | succ m => exact congrArg Nat.succ (ih (T.pair.inj eq).2)

theorem show_inj {v w : Config Q} (eq : showConfig v = showConfig w) : v = w := by
  obtain ⟨a,b⟩ := T.pair.inj eq
  obtain ⟨c,d⟩ := T.pair.inj a
  have q := Visible.control.inj (T.atom.inj c)
  cases v; cases w
  rw [Config.mk.injEq]
  exact ⟨q,tally_inj d,tally_inj b⟩

def glyph : M.G → M.Check
  | .tick => .tick
  | .tip a => .count a
  | .event i => .event i
  | .last => .list

def combine : M.Check → M.Check → M.Check
  | .tick, .count a => if a = .zero then .bad else .count a
  | .event i, .count a =>
    if a = (M.code.get i).left then .expect (M.code.get i).right else .bad
  | .expect b, .count a => if a = b then .move else .bad
  | .move, .list => .list
  | _, _ => .bad

/-- The left image appends the fixed final configuration. The right
    image will receive the input configuration as an extra first row. -/
def image (side : Bool) : M.G → T (Visible Q)
  | .tick => atom .tick
  | .tip a => tally (a.extra side)
  | .event i =>
    let c := M.code.get i
    atom (.control (if side then c.target else c.source))
  | .last => if side then atom .last else pair (showConfig M.stop) (atom .last)

def diagram : Diagram M.G (Visible Q) M.Check :=
  ⟨M.glyph,M.combine,.list,M.image⟩

end Machine
end JCA.Repeated

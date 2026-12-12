import JCA.Repeated.CM2
import JCA.Repeated.Stacks

/- One fixed finite stack machine interprets a CM2 program stored on the
   first two stacks. The other three stacks hold the two counters and
   the remaining number of instructions to skip. -/
namespace JCA.Repeated.Interpreter
open Stacks CM2 Binary

inductive Symbol where
  | il | ir | dl | dr | tick | sep
  deriving DecidableEq

inductive PC where
  | seek | pass | count | rewind | fetch | clear | stop
  deriving DecidableEq

def symbols : Cover Symbol :=
  ⟨[.il,.ir,.dl,.dr,.tick,.sep],fun s => by cases s <;> simp⟩
def controls : Cover PC :=
  ⟨[.seek,.pass,.count,.rewind,.fetch,.clear,.stop],fun s => by cases s <;> simp⟩

abbrev Tape := List Symbol
abbrev Node := Frame PC Symbol
abbrev Top := Heads Symbol

def ticks : Nat → Tape
  | 0 => []
  | n+1 => .tick :: ticks n

def node (p : PC) (l r : Tape) (x y k : Nat) : Node :=
  ⟨p,l,r,ticks x,ticks y,ticks k⟩

def move (h : Top) (p : PC) (x y k : Tape) : Node :=
  ⟨p,h.r.toList ++ h.l.toList,[],x,y,k⟩

/-- Output replaces the observed heads only. All untouched tails
    are restored by Engine.step. -/
def dispatch (p : PC) (h : Top) : Node :=
  let l := h.l.toList
  let r := h.r.toList
  let x := h.x.toList
  let y := h.y.toList
  let k := h.k.toList
  match p with
  | .seek =>
    if h.k.isSome then
      if h.r.isSome then move h .pass x y [] else ⟨.seek,l,r,x,y,[]⟩
    else ⟨.fetch,l,r,x,y,k⟩
  | .pass =>
    if h.r = some .sep then move h .seek x y k else move h .pass x y k
  | .count =>
    if h.r = some .sep then move h .rewind x y k else move h .count x y (.tick :: k)
  | .rewind =>
    if h.l.isSome then ⟨.rewind,[],l ++ r,x,y,k⟩ else ⟨.seek,l,r,x,y,k⟩
  | .fetch =>
    match h.r with
    | some .il => move h .pass (.tick :: x) y k
    | some .ir => move h .pass x (.tick :: y) k
    | some .dl => if h.x.isSome then move h .count [] y k else move h .pass x y k
    | some .dr => if h.y.isSome then move h .count x [] k else move h .pass x y k
    | _ => ⟨.clear,l,r,x,y,k⟩
  | .clear =>
    if h.l.isSome then ⟨.clear,[],r,x,y,k⟩ else
    if h.x.isSome then ⟨.clear,l,r,[],y,k⟩ else
    if h.y.isSome then ⟨.clear,l,r,x,[],k⟩ else
    ⟨.stop,l,r,x,y,k⟩
  | .stop => ⟨.stop,l,r,x,y,k⟩

def E : Engine PC Symbol :=
  ⟨fun z => dispatch z.1 z.2,node .stop [] [] 0 0 0⟩

theorem loop : E.step E.stop = E.stop := rfl

theorem restored (xs : Tape) : xs.head?.toList ++ xs.tail = xs := by cases xs <;> rfl

inductive Goes : Node → Node → Prop
  | same (s) : Goes s s
  | step {s t} : Goes (E.step s) t → Goes s t

variable {s t u : Node}

theorem Goes.trans (h : Goes s t) (g : Goes t u) : Goes s u := by
  induction h with
  | same => exact g
  | step _ ih => exact .step (ih g)

instance : Trans Goes Goes Goes := ⟨Goes.trans⟩

theorem single {x y : Node} (eq : E.step x = y) : Goes x y := .step (eq.symm ▸ .same y)

theorem Goes.accept (h : Goes s t) (run : E.Runs t) : E.Runs s := by
  induction h with
  | same => exact run
  | step _ ih => exact .more (ih run)

def iter : Nat → Node → Node
  | 0,s => s
  | n+1,s => iter n (E.step s)

theorem finite (h : E.Runs s) : ∃ n, iter n s = E.stop := by
  induction h with
  | done => exact ⟨0,rfl⟩
  | more _ ih => obtain ⟨n,p⟩ := ih; exact ⟨n+1,p⟩

theorem advance (n : Nat) (s : Node) : iter n (E.step s) = E.step (iter n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact ih (E.step s)

theorem Goes.retain (h : Goes s t) {n : Nat} (hit : iter n s = E.stop) : iter n t = E.stop := by
  induction h with
  | same => exact hit
  | step _ ih => apply ih; rw [advance,hit,loop]

end JCA.Repeated.Interpreter

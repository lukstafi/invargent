import InvarGenT.Indexed.Program
import InvarGenT.Linear.Branches

namespace InvarGenT.Indexed.Sign
open Symbolic SortModel

def n : Num := .var 0
def k : Num := .var 1
def p : Num := .var 2
def z : Num := .var 3
def lit (x : Int) : Num := .lit x
def neg (x : Num) : Num := .app Op.mul (lit (-1)) x
def plus := Term.app (M := integers) Op.add
def larger := Term.app (M := integers) Op.max

def packet : Decl where
  tag := 1
  result := p
  guard := [.eq z p]
  arity := 1
  field _ := .int z

def pre : List Atom :=
  [.le (lit (-1)) k, .le k (lit 1),
   .le (lit 1) (larger (neg n) k), .le (lit 1) (larger (plus n (lit 1)) (neg k))]

def spec : Schema := ⟨pre,.arr (.int n) (.data 1 k)⟩

def value : Number := .ref 1 [] n
def pack (v : Int) : Code :=
  .construct packet [(2,lit v),(3,lit v)] fun _ => .number (.lit v)

/-- The negative branch returns −1. At zero the other branch returns 1. -/
def classify : Code :=
  .abs (n := 2) (fun _ => .bind 1) (fun _ => 1)
    (fun i _ => if i.val = 0 then ⟨value,.lit (-1)⟩ else ⟨.lit 0,value⟩)
    (fun i => if i.val = 0 then pack (-1) else pack 1)

def sign : Definition := ⟨0,spec,[(1,1)],classify⟩

theorem checked_sign : sign.check Linear.piecewise 0 [] [] := by decide

theorem classify_iff (ρ : Val) :
    allHold ρ pre ↔ ρ 1 = if ρ 0 < 0 then -1 else 1 := by
  simp [allHold,pre]
  change ((-1 : Int) ≤ ρ 1 ∧ ρ 1 ≤ 1 ∧ 1 ≤ max (-1 * ρ 0) (ρ 1) ∧
    1 ≤ max (ρ 0 + 1) (-1 * ρ 1)) ↔ _
  split <;> omega

end InvarGenT.Indexed.Sign

namespace InvarGenT.Indexed.Sign

def key : Key := ⟨n,lit 0,lit (-1),lit 1⟩

def payload : Number := .ref 2 [] z
def openPacket : Code :=
  .openAt (.unpack packet (fun _ => 2)) (.data 1 k)
    (.app (.int n) (.var 0 []) (.number value))
    (.assertLe (.lit (-1)) payload (.assertLe payload (.lit 1) (.number (.lit 0))))

def client (choice : Key) : Definition :=
  ⟨3,⟨[],.arr (.int n) (.int (lit 0))⟩,[],
    .abs (n := 1) (fun _ => .bind 1) (fun _ => 0) (fun _ => Fin.elim0)
      (fun _ => .supply 1 choice openPacket)⟩

def check (choice : Key) := verify Linear.piecewise 0 [] [] [sign,client choice]

theorem accepts : check key := by decide

theorem typed :
    WellTyped (invariant []) (global []) [sign.erase,(client key).erase] :=
  verified (ds := [sign,client key]) Linear.piecewise_trusted accepts

theorem rejects_tie : check { key with rhs := lit 1 } = false := by decide

theorem tie_separates :
    (∀ ρ : Val, ρ 0 ≠ 0 → key.value ρ = ({ key with rhs := lit 1 } : Key).value ρ) ∧
      key.value (fun _ => 0) ≠ ({ key with rhs := lit 1 } : Key).value (fun _ => 0) := by
  refine ⟨fun ρ away => ?_,by decide⟩
  change (if ρ 0 < 0 then (-1 : Int) else 1) = if ρ 0 < 1 then -1 else 1
  split <;> split <;> omega

theorem rejects_payload : check { key with yes := z } = false := by decide

end InvarGenT.Indexed.Sign

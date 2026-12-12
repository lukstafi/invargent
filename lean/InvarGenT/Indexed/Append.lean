import InvarGenT.Indexed.Program
import InvarGenT.Linear.Solver

namespace InvarGenT.Indexed.Append
open Symbolic SortModel

def vector (n : Num) : TypeExpr := .data 0 n
def add := Term.app (M := integers) Op.add

def n : Num := .var 0
def m : Num := .var 1
def k : Num := .var 2
def h : Num := .var 3
def num (x : Int) : Num := .lit x

def nil : Decl where
  tag := 0
  result := num 0
  guard := []
  arity := 0
  field := Fin.elim0

def cons : Decl where
  tag := 0
  result := add k (num 1)
  guard := [.le (num 0) k]
  arity := 2
  field i := if i.val = 0 then .int h else vector k

def schema (out : Num) : Schema :=
  ⟨[],.arr (vector n) (.arr (vector m) (vector out))⟩

/-- Program names 0, 1, 2 and 3 denote append, head, tail and ys.
    Index names occupy a separate namespace. -/
def call : Code :=
  .app (vector m)
    (.app (vector k) (.var 0 [(0,k)]) (.var 2 []))
    (.var 3 [])

def step : Code :=
  .construct cons [(2,add k m)] fun i => if i.val = 0 then .var 1 [] else call

def receive (body : Code) : Code :=
  .abs (n := 1) (fun _ => .bind 3) (fun _ => 0) (fun _ => Fin.elim0) (fun _ => body)

def body : Code :=
  .abs (n := 2)
    (fun i => if i.val = 0 then .unpack nil Fin.elim0 else .unpack cons (fun j => j.val+1))
    (fun _ => 0) (fun _ => Fin.elim0)
    (fun i => receive (if i.val = 0 then .var 3 [] else step))

def append (out : Num) : Definition := ⟨0,schema out,[],body⟩

def check (labels : List Nat) (out : Num) := verify Linear.solve 0 labels [] [append out]

theorem accepted : check [0] (add n m) := by decide
theorem missing : check [] (add n m) = false := by decide
theorem wrong : check [0] n = false := by decide

theorem typed :
    WellTyped (invariant [0]) (global []) [(append (add n m)).erase] :=
  verified (ds := [append (add n m)]) Linear.trusted accepted

theorem all_lengths (a b : Int) :
    Typed (invariant [0]) true ((global []).push 0 (schema (add n m)).denotes)
      body.erase (.arr (.data 0 [] [a]) (.arr (.data 0 [] [b]) (.data 0 [] [a+b]))) := by
  let ρ : Val := fun i => if i = 0 then a else b
  have ok : (append (add n m)).check Linear.solve 0 [0] [] :=
    by decide
  have good := (append (add n m)).sound Linear.trusted ok
  cases good with
  | recursive _ _ t _ => exact t _ ⟨ρ,by simp [append,schema,allHold],rfl⟩

end InvarGenT.Indexed.Append

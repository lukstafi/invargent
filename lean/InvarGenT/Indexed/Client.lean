import InvarGenT.Indexed.Append
import InvarGenT.Indexed.Link

namespace InvarGenT.Indexed.Append
open Symbolic SortModel

def signature := [nil,cons]

theorem inferred : result Linear.solve 0 signature = [0] := by decide

def arg (a : Int) : Schema := ⟨[],vector (num a)⟩

def use (a b : Int) : Code :=
  .app (vector (num b))
    (.app (vector (num a)) (.var 0 [(0,num a),(1,num b)]) (.var 4 [])) (.var 5 [])

def job (a b : Int) : Job where
  signature := signature
  globals := [(4,arg a),(5,arg b)]
  defs := [append (add n m)]
  main := use a b
  expected := vector (add (num a) (num b))

theorem calls : (job 2 1).check Linear.solve 0 := by decide

def short (a b : Int) : Job := { job a b with expected := vector (num a) }

theorem rejects : (short 2 1).check Linear.solve 0 = false := by decide

def broken : Decl := { nil with result := num (-1) }

theorem veto : result Linear.solve 0 (broken :: signature) = [] := by decide

theorem rejected_with_broken :
    ({ job 2 1 with signature := broken :: signature } : Job).check Linear.solve 0 = false := by
  decide

end InvarGenT.Indexed.Append

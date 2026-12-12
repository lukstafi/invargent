import InvarGenT.Progress.Job
import InvarGenT.Indexed.Sign

namespace InvarGenT.Progress.Decision
open Runtime Indexed Indexed.Sign

def test (x : Int) (choice : Key) : Job where
  signature := [packet]
  globals := []
  defs := [sign,client choice]
  main := .app (.int (lit x)) (.var 3 [(0,lit x)]) (.number (.lit x))
  expected := .int (lit 0)

def evaluate (x : Int) (choice : Key) :=
  Screen.accepts (test x choice) Linear.piecewise 0

def flipped : Key := { key with rhs := lit 1 }

def dictionary : Table where
  tag _ := 0
  code
    | .abs (n := 2) .. => 0
    | _ => 1
  blockAt _ := some packet.ctor
  fnAt
    | 0 => some classify.erase
    | _ => some (client key).body.erase

def engine := dictionary.machine noCalls

def output (d : Nat) (x : Int) (choice : Key) :=
  engine.run d blank (test x choice).program >>= engine.read

theorem labels : Indexed.result Linear.piecewise 0 [packet] = [] := by decide

open Symbolic SortModel in
theorem checked (x : Int) : (test x key).check Linear.piecewise 0 := by
  unfold Job.check
  rw [show (test x key).signature = [packet] from rfl,labels]
  simp only [test,validate,Bool.and_eq_true]
  refine ⟨checked_sign,by decide,?_⟩
  change run Linear.piecewise 0 (.and
    (.and .top (.and (eqn (lit x) (lit x)) (eqn (lit 0) (lit 0))))
    (.and .top (eqn (lit x) (lit x)))) = true
  have same (u : Indexed.Num) : SortModel.clean (M := integers) (eqn u u) = .top := by
    simp [eqn,SortModel.clean,simple]
  simp only [run,diagnose,prepare,simplify,SortModel.clean,same,both]
  rfl

theorem accepted (x : Int) : evaluate x key := by
  rw [evaluate,Screen.accepts,checked]
  change true && Screen.registers [packet] [sign,client key] (test 0 key).main &&
    Screen.screen (test 0 key) Linear.piecewise 0 = true
  decide

theorem misplaced (x : Int) : evaluate x flipped = false := by
  have no : (client flipped).check Linear.piecewise 0 [] (sign.extend []) = false := by decide
  simp only [evaluate,Screen.accepts,Job.check,test,labels,validate,no,Bool.false_and,Bool.and_false]

end InvarGenT.Progress.Decision

import JCA.Decision.Interface

namespace JCA.Decision.Syntax.Demo
open Expr

def a := app 0 []
def f (x y : Expr) := app 1 [x,y]

def early : Problem :=
  ⟨[0,2],[true,false,true],[(var 0,f (var 2) a)],[(var 1,var 2)]⟩

def late : Problem :=
  ⟨[0,2],[true,true,false],[(var 0,f (var 1) a)],[(var 2,var 1)]⟩

def proper : Problem :=
  ⟨[0,2],[true,false,true,false],[(var 0,f (var 2) (f (var 2) a))],
    [(var 1,f (var 2) (var 3))]⟩

/-- The premise tests an actual output, so the solver uses its general
    bounded search. Setting y = f(h,h) forces h = a at each active input. -/
def testsOutput : Problem :=
  ⟨[0,2],[true,false],[(var 1,f a a)],[(var 0,a)]⟩

/-- A joint witness would contain itself as a proper subtree. -/
def impossible : Problem :=
  { testsOutput with conclusion := [(var 0,f (var 0) a)] }

example : impossible.solve = .no := by
  simp [Problem.solve,impossible,testsOutput,a,f,readRow,read,Problem.rank,Active.assemble]
  rfl

example : early.solve = .no := by
  simp [Problem.solve,early,a,f,readRow,read,Problem.rank,Active.assemble] <;> rfl
example : late.solve = .answer [(var 2,var 1)] := by
  simp [Problem.solve,late,a,f,readRow,read,Problem.rank,Active.assemble] <;> rfl

example : proper.solve = .answer [(var 1,var 0),(var 3,f (var 2) a)] := by
  simp [Problem.solve,proper,a,f,readRow,read,Problem.rank,Active.assemble]
  rfl

example : testsOutput.solve = .answer [(var 1,f (var 0) (var 0))] := by
  simp [Problem.solve,testsOutput,a,f,readRow,read,Problem.rank,Active.assemble]
  rfl

example : (Problem.mk [0] [true,false] [] [(var 0,var 1)]).solve = .answer [] := by
  simp [Problem.solve,a,f,readRow,read,Problem.rank,Active.assemble] <;> rfl

/-- Missing ground symbol, wrong constructor, wrong arity and undeclared
    variable each report malformed input. -/
example : (Problem.mk [1,2] [] [] []).solve = .invalid := by
  simp [Problem.solve,a,f,readRow,read,Problem.rank,Active.assemble] <;> rfl
example : (Problem.mk [0] [] [(a,app 1 [])] []).solve = .invalid := by
  simp [Problem.solve,a,f,readRow,read,Problem.rank,Active.assemble] <;> rfl
example : (Problem.mk [0,2] [] [(a,app 1 [a])] []).solve = .invalid := by
  simp [Problem.solve,a,f,readRow,read,Problem.rank,Active.assemble] <;> rfl
example : (Problem.mk [0,2] [false] [] [(var 1,a)]).solve = .invalid := by
  simp [Problem.solve,a,f,readRow,read,Problem.rank,Active.assemble] <;> rfl

end JCA.Decision.Syntax.Demo

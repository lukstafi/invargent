import JCA.DAG.MachineRun
import JCA.DAG.CommonRun

namespace JCA.DAG.Controls

def rank (f : Fin 2) := if f.val = 0 then 0 else 2

theorem arity : ∀ f, rank f ≤ 2 := by decide
def alphabet : Alphabet rank := ⟨.node 0 Fin.elim0,0,1,by decide⟩

/-- Premise f(x,y) = f(y,z). Decomposition gives x = y = z. -/
def chain : Table rank 3 5 := #v[
  .input 0,.input 1,.input 2,.node 1 #v[0,1],.node 1 #v[1,2]]

example : (graph chain).verify [(3,4)] [(0,2)] = true := by decide
example : (graph chain).verify [(0,1),(1,2)] [(3,4)] = true := by decide
example : (graph chain).verify [(0,1)] [(3,4)] = false := by decide

/-- A cycle first appears after identifying the two variables. -/
example : (graph chain).verify [(2,3)] [] = true := by decide
example : (graph chain).verify [(0,2),(2,3)] [] = false := by decide

def conflict : Table rank 1 3 := #v[.input 0,.node 0 #v[],.node 1 #v[1,1]]
example : (graph conflict).verify [(0,1),(0,2)] [] = false := by decide

def copy : Problem rank 2 2 := ⟨#v[.input 0,.input 1],[],[(0,1)]⟩
def share : Plan rank 2 1 := ⟨#v[.input 0],#v[0,0]⟩
def early : Mask 2 := #v[true,false]

example : check early copy share = true := by decide
example : check #v[false,true] copy share = false := by decide

/-- The proposed answer depends on a later input. -/
def late : Plan rank 2 1 := ⟨#v[.input 1],#v[0,0]⟩
example : check #v[false,true] copy late = false := by decide

/-- An unreachable cycle is still malformed. -/
def dead : Plan rank 2 2 := ⟨#v[.input 0,.node 1 #v[1,1]],#v[0,0]⟩
example : check early copy dead = false := by decide

def bits := (candidate rank 2 1).pack ⟨1,share⟩
example : bitCheck early copy 1 bits = true := by decide
example : bitCheck early copy 0 bits = false := by decide
example : bitCheck early copy 1 (bits ++ [true]) = false := by decide

/-- A root pointer equal to the table length. -/
example : bitCheck early copy 1 [true,false,false,false,true,false,false] = false := by decide

example : measured arity early copy 1 bits = (true,1740) := by decide
example : checkCost 2 2 1 0 1 2 = 29751 := by decide

def goal : Constraint rank (Fin 2) := [⟨.hole 0,.hole 1⟩]

theorem copy_rep : copy.Represents [] goal := by
  refine ⟨fun i => .hole i,?_,rfl,rfl⟩
  intro i
  have h : i = 0 ∨ i = 1 := by omega
  rcases h with rfl | rfl <;> rfl

example : HasPrefixAnswer (universal early) (fun _ : Unit => []) (fun _ => goal) :=
  bitCheck_sound alphabet copy_rep (K := 1) (s := bits) (by decide)

def source := sourceOf (fun i => i.val = 0) [] goal

example : machine rank 2 source bits = true := by decide
example : machine rank 2 source [] = false := by decide
example : machine rank 2 (source ++ [false]) bits = false := by decide

def cyclic : Problem rank 2 3 :=
  ⟨#v[.input 0,.input 1,.node 1 #v[2,2]],[],[(0,1)]⟩
def badSource := (instanceCodec rank).pack ⟨2,3,early,cyclic⟩

example : machine rank 2 badSource bits = false := by decide

example : execute arity source bits = (true,1887) := by decide
example : execute arity source [] = (false,90) := by decide
example : execute arity badSource bits = (false,3339) := by decide

def identity : Plan rank 1 1 := ⟨#v[.input 0],#v[0]⟩

/-- Each row can be activated. The two assignments disagree on x. -/
def separate : Family rank 1 3 2 :=
  ⟨conflict,#v[[(0,1)],[(0,2)]],#v[[(0,1)],[(0,2)]]⟩

example : ∀ i, check #v[true] (separate.row i) identity := by decide
example : Family.verify #v[true] separate identity = false := by decide

/-- Pooling for relevance would allow row two to borrow row one's
    assumption. Its own premise is empty. -/
def borrow : Family rank 1 3 2 :=
  ⟨conflict,#v[[(0,1)],[]],#v[[],[(0,1)]]⟩

example : check #v[true] borrow.pooled identity = true := by decide
example : Family.verify #v[true] borrow identity = false := by decide

def localGoal : Family rank 1 3 2 := { borrow with goals := #v[[(0,1)],[]] }
example : Family.verify #v[true] localGoal identity = true := by decide

/-- Distinct addresses can denote the same variable. -/
def duplicate : Table rank 1 2 := #v[.input 0,.input 0]
example : (graph duplicate).verify [] [(0,1)] = true := by decide

/-- Empty domains require neither a dummy gate nor a root pointer. -/
def emptySource := (instanceCodec rank).pack ⟨0,0,#v[],⟨#v[],[],[]⟩⟩
example : machine rank 2 emptySource [false] = true := by decide
example : machine rank 2 emptySource [] = false := by decide

end JCA.DAG.Controls

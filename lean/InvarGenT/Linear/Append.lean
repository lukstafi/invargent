import InvarGenT.Linear.Solver

namespace InvarGenT.Linear.Append
open Indexed Symbolic Symbolic.SortModel

def n : Indexed.Num := .var 0
def m : Indexed.Num := .var 1
def k : Indexed.Num := .var 2
def num (i : Int) : Indexed.Num := .lit i
def plus := Term.app (M := integers) Op.add
def times := Term.app (M := integers) Op.mul
def eq := Test.eq (M := integers)
def le := Test.le (M := integers)

def nilGoal : F :=
  .imp [eq n (num 0)] (.atom (eq m (plus n m)))

def consGoal : F :=
  .imp [eq n (plus k (num 1)), le (num 0) k, le (num 0) m]
    (.and (.atom (eq (plus n m) (plus (plus k m) (num 1))))
          (.atom (le (num 0) (plus k m))))

def wrong : F :=
  .imp [eq n (plus k (num 1)), le (num 0) k, le (num 0) m]
    (.atom (eq (plus n m) (plus k m)))

def missing : F :=
  .imp [eq n (plus k (num 1)), le (num 0) k]
    (.atom (le (num 0) (plus k m)))

def impossible : F := .imp [le n m,le (plus m (num 1)) n] (.atom (le (num 1) (num 0)))

def scalar : F :=
  .imp [le (times (num 3) n) m] (.atom (le (times n (num 6)) (plus m m)))

theorem nil_ok : Indexed.run solve 0 nilGoal := by decide
theorem cons_ok : Indexed.run solve 0 consGoal := by decide
theorem wrong_rejected : Indexed.run solve 0 wrong = false := by decide
theorem without_invariant : Indexed.run solve 0 missing = false := by decide
theorem inconsistent : Indexed.run solve 0 impossible := by decide
theorem multiply : Indexed.run solve 0 scalar := by decide

theorem append_valid (ρ : Val) : Indexed.valid ρ nilGoal ∧ Indexed.valid ρ consGoal :=
  ⟨Indexed.checked trusted nil_ok ρ,Indexed.checked trusted cons_ok ρ⟩

end InvarGenT.Linear.Append

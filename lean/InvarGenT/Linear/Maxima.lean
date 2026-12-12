import InvarGenT.Linear.Branches
import InvarGenT.Linear.Append

namespace InvarGenT.Linear.Maxima
open Indexed Symbolic Symbolic.SortModel Append

def minimum := Term.app (M := integers) Op.min
def maximum := Term.app (M := integers) Op.max
def negative (x : Indexed.Num) := times (num (-1)) x
def abs (x : Indexed.Num) := maximum x (negative x)

def sum : F :=
  .atom (eq (plus (minimum n m) (maximum n m)) (plus n m))

def absPositive : F := .atom (le (num 0) (abs n))

def positive : F := .imp [le (num 1) (abs n)] (.atom (le (num 1) n))

def contradiction : F :=
  .imp [le (abs n) (num 0)] (.atom (eq n (num 0)))

def triangle : F :=
  .atom (le (abs (plus n m)) (plus (abs n) (abs m)))

def minBound : F :=
  .imp [eq (maximum n m) k] (.and (.atom (le n k)) (.atom (le m k)))

theorem min_max : Indexed.run piecewise 0 sum := by decide
theorem nonnegative : Indexed.run piecewise 0 absPositive := by decide
theorem zero_absolute : Indexed.run piecewise 0 contradiction := by decide
theorem triangle_valid : Indexed.run piecewise 0 triangle := by decide
theorem upper_bounds : Indexed.run piecewise 0 minBound := by decide

/-- The positive arm alone would prove the claim. A negative argument
    activates the other arm and falsifies it. -/
theorem dropped_arm : Indexed.run piecewise 0 positive = false ∧
    ¬ Indexed.valid (fun _ => -1) positive := by
  refine ⟨by decide,?_⟩
  intro yes
  have bad : (1 : Int) ≤ -1 := yes (by
    intro a m
    cases List.mem_singleton.mp m
    change (1 : Int) ≤ max (-1) (-1 * -1)
    decide)
  omega

end InvarGenT.Linear.Maxima

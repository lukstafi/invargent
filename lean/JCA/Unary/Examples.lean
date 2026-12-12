import JCA.Unary.Solver

namespace JCA.Unary.Examples

def g : Unit ⊕ Nat := .inl ()
def x : Unit ⊕ Nat := .inr 4
def y : Unit ⊕ Nat := .inr 9

/-- The coordinates are sparse and shared between equations. -/
def unique : System Unit Nat := [([x,x],[y,g]),([g,g,g],[y])]
def half : System Unit Nat := [([x,x],[g])]
def negative : System Unit Nat := [([x,g],[])]
def noLetters : System Empty Nat := [([.inr 1,.inr 1],[.inr 7])]
def recover (s : System Unit Nat) := (solve s).map fun σ => (σ 4,σ 9)

theorem solution : recover unique = some ([(),()],[(),(),()]) := by decide
theorem nonintegral : (solve half).isSome = false := by decide
theorem sign : (solve negative).isSome = false := by decide
theorem empty : (solve noLetters).isSome := by decide

theorem satisfiable : Sat unique := by decide
theorem no_half : ¬Sat half := by decide
theorem no_negative : ¬Sat negative := by decide
theorem empty_sat : Sat noLetters := by decide

/-- Over two letters, length alone does not test equality. -/
def distinct : System Bool Empty := [([.inl true],[.inl false])]

theorem boundary : (solveLengths distinct).isSome ∧ ¬Sat distinct := by
  refine ⟨by decide,?_⟩
  rintro ⟨σ,ok⟩
  have bad : [true] = [false] := ok _ (.head _)
  contradiction

end JCA.Unary.Examples

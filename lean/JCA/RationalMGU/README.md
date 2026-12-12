# Rational solutions as finite graphs

Run `lake build JCA.RationalMGU` in `lean/`. The main declarations are in
`JCA.Rational`. The syntax is the same finite list of equations as in the
finite-tree development. [Base](Base.lean) interprets each term over
[rational trees](../Rational/Core.lean), where a path may be arbitrarily
long but only finitely many different subtrees occur.

A `Presentation` names one state per public coordinate and gives each
state one instruction. It either reads a parameter or builds a constructor
from other states. Edges can form cycles. [Step](Step.lean) constructs the
unique solution at any assignment of rational trees to the parameters.
The path observation consumes one index per constructor. Reading a
parameter transfers the rest of the path to the assigned tree. Finiteness
follows by taking the state observations together with the descendants of
the finitely many parameter values used by the graph.

## From equations to a presentation

[Projection](Projection.lean) proves `present_of_sat`. If an equation
system has a solution, a single finite graph describes exactly the
solutions on the public coordinates. The private variable type may be
infinite. Only the names written in the equations matter.

* [Written](Written.lean) collects the subterms on both sides and adds
  the requested public coordinates, including unused names.
* [Closure](Closure.lean) identifies equated terms, closes under congruence
  and identifies corresponding children of equal constructors. Every
  solution respects this equivalence. A witness therefore rules out a
  class containing two different constructor symbols.
* [Graph](Graph.lean) assigns one instruction to each class. All the
  constructor terms in a class agree on their symbol and successor
  classes. A class with only variables reads a fresh parameter.
* [Solution](Solution.lean) shows how a run gives back a solution of all
  the equations. Structural induction on each written term suffices,
  including when its value contains itself. The converse labels the
  classes by any given solution. `Closure.satisfiable_iff` shows that
  conflicting labels are the only obstruction when the ground algebra
  is inhabited.

The graph in `present_with_size` lists one state per written subterm
occurrence and public coordinate. Repeated states in the list describe
the same equivalence class. The proof uses classical choice. For an
executable checker see [RationalSearch](../RationalSearch/README.md).

## From a presentation to equations

[Equations](Equations.lean) proves `equations_of_present` by writing
one equation per public coordinate and state. A cycle becomes a literal
cycle in the equations. [Finite](Finite.lean) proves `finite_equations`
with at most `2n + 1` private names for a list of `n` states. It keeps
only parameters that occur and, if possible, one spare parameter so
an assignment can extend even when no ground tree exists.

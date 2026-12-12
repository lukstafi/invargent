# When can SMT Real stand in for rational indices?

Run `lake build InvarGenT.Rational` from the Lean project.
The starting points are the [ICFP checker](../../../doc/icfp27/sec-checker.tex#L167),
[Checker.query](../../../src/Checker.ml#L1630) and the
[regression cases](../../../src/CheckerTest.ml#L1688).

[checked](Bridge.lean) proves soundness for the named arithmetic
fragment. Feed each request to a solver over a larger number sort.
If its definite answers are true there, acceptance implies the
original formula at every **rational** valuation. The proof includes
freshness, splitting, SAT routing and the arithmetic translation.
It allows `unknown` without drawing any conclusion from it.

## Linear formulas

[Axis](Axis.lean) states the laws used for the larger sort. Integer
multiples act on a divisible linearly ordered abelian group.
Every element has an integer ceiling. [Subsort](Subsort.lean)
constructs the rationals inside it. A rational is exactly a value whose
positive integer multiple equals an integer. Equality of fractions is
cross multiplication. [Numbers](Numbers.lean) adds multiplication for
the polynomial language.

[Formula.rational_iff](Transfer.lean) preserves the truth value at
every assignment of the free rational parameters. Quantifiers may
alternate freely between the number sort and unchanged sorts. In
particular, an integer may depend on a real, and a later real on that
integer. [Free](Free.lean) also proves equivalence of satisfiability
and validity when the free variables can take arbitrary values.

The danger is rounding too early. A later integer test can distinguish
two real assignments that agree on the comparisons written so far.
Instead, record the **ceiling** of each of finitely many linear forms.
This records every comparison of each form with an integer.

* [Linear](Linear.lean) isolates the newest variable. The order of two
  test endpoints is another linear test after clearing their positive
  denominators. Their offsets stay on the integer side.
* [Cuts](Cuts.lean) places a new value among a finite list of endpoints
  in a second model with the same endpoint order.
* [Extension](Extension.lean) needs just two endpoints per linear form.
  If its ceiling is c, preserve the tests against c and c−1. Then every
  integer threshold gives the same answer. An integer binder can use
  the identical integer in both models.

## Nonlinear tests and the query boundary

[Polynomial](Polynomial.lean) and [Normalize](Normalize.lean) expand
products, align denominators and cancel monomials. A difference is linear
if the remaining monomials are integer products or single number
variables. The pure integer part may contain products of any degree.
[Atoms](Atoms.lean) also verifies the maximum and minimum tests,
conditional keys, integrality and the graph of the floor operation.
[Binders](Binders.lean) converts named variables to stack indices.
Even names denote rational slots and odd names denote integer slots.

For nonlinear tests we can still embed a rational witness into the
larger sort. [Polarity](Polarity.lean) traces the direction through
negations and quantifiers. A validity check asks whether the **negated**
goal has a model. If every rational model would give a Real model,
`unsat` rules out both. [Filter](Filter.lean) discards nonlinear
`sat` answers. It also discards `unsat` when the direction fails.

[Irrational](Irrational.lean) proves by integer descent that a square
root of two in the larger sort cannot be rational.
[Controls](Controls.lean) shows how it can fool both a witness search
and a counterexample search. The same guard also
discards a real counterexample to x² ≤ 1 even though x = 2 works over
the rationals. [NamedControls](NamedControls.lean) checks the two
solver paths by kernel reduction and validates ∀x ∃i. floor(x) = i.

## Indexed types

[Typed.linear_iff](Typed.lean) extends transfer to whole formulas with
finite type trees. A variable of sort Ty can stand for an arbitrarily
large tree. The proof allows any bound on the number fields and type
arguments of a constructor. Discrete fields, including integer indices,
can be part of its tag. The signature needs a constructor with no type
arguments.

[Graph](Graph.lean) compiles the equality of two compound type terms
by matching them against the same fresh type. One child equation per
argument and one arithmetic equation per field suffice. Each inner
type variable gets a fresh stack position. [Mixed.transfer](Mixed.lean)
handles any alternation of number, type and shared quantifiers in the
resulting language. [Elementarity](Elementarity.lean) also preserves the
original free type and number parameters under inclusion.

The key step is [Frame.add_tree](MoreTrees.lean). A quantified type
might contain thousands of unequal irrational fields. We cannot assume
an order-preserving linear map from all its labels into the rationals.

1. A bounded collection of paths exposes only the subtrees that later
   tests can inspect. Remember their tags and their equality relation.
   For their numeric fields use [Parallel](Parallel.lean), which
   preserves bounded comparisons independently of the number of
   previously exposed fields.
2. Mark those constructor nodes. Rebuild equal marked subtrees together.
   At an unmarked child, reuse its earlier partner if a path near an
   old root reached the same tree. Give the other children fresh labels.
3. [Collisions](Collisions.lean) proves that reconstruction introduces
   no new equalities. Comparison with a copied tree can expose a whole
   chain of marked nodes. The old observation depth pays for this
   chain twice, once to force a copy and once to rule out a collision.
   Each descent strictly decreases the number of marks at or below the
   current depth.

[Typed.filter_correct](TypedFilter.lean) guards nonlinear answers.
[Hidden.type_witness](Hidden.lean) explains why
[has_real_existential](../../../src/Checker.ml#L1601) counts
**type** witnesses. Use the three constructors Unit, Fun and Box(x).
Ask for t distinct from Unit and all Fun(u,v), with
∀x. t = Box(x) → x² = 2. Only the type witness is existential.
The formula holds in a larger model containing a square root of two
and fails over the rationals. Replacing x² = 2 by 2x = 1 makes the
formula linear and true in both. These are semantic controls. They
make no claim about solver performance on quantified datatypes.

## A concrete countermodel

[Q2.separation](Separation.lean) proves the distinction for both
arithmetic and type witnesses without assuming that a larger model or
a square root exists. [Q2.model](Algebra.lean) constructs the larger
sort from fractions (a + b√2)/d with integer a, b and positive d.
The element (0 + 1√2)/1 squares to two.

[Comparison](Comparison.lean) compares two numerators by repeatedly
multiplying both by 1 + √2. This sends (a,b) to (a + 2b, a + b).
Stop when both coordinates agree on the order. Each step that fails
to settle the order decreases the sum of the absolute differences.
[Ordered](Ordered.lean) lifts the order to fractions and constructs
integer ceilings. [Scale](Scale.lean) proves that every positive
element has a positive integer multiple at least one.

## A proposed extension for strict inequalities

[Query.robust_sat](Cover.lean) and [Typed.robust_sat](TypedCover.lean)
give a sufficient condition for keeping both answers to a nonlinear
query. Apply the test to the formula submitted for **satisfiability**.
For example, the counterexample query for x² ≤ 1 asks for 1 < x².

* Every nonlinear arithmetic comparison must be strict after following
  the negations around it. Type equations must pass the linear test.
  Weak inequalities and equalities can remain in the linear part.
* An existential under an odd number of negations must have a linear
  body. This applies even to integer quantifiers.

Take a solution in the larger sort. Keep the linear constraints.
[Continuity](Continuity.lean) finds a positive radius around the
solution within which each selected strict inequality survives.
[Mesh](Mesh.lean) replaces that neighborhood by finitely many linear
bounds c−1 < dx ≤ c. The original point satisfies those bounds.
Linear transfer now gives a rational point satisfying the original
constraints, including equalities shared with the nonlinear part.
The proof assumes products of nonnegative elements are nonnegative.
It also uses the integer multiple property in [Scale](Scale.lean).

[checked_improved](Improved.lean) applies this test before falling back
to the old guard. [Sharp](Sharp.lean) checks that the new guard accepts
a countermodel to x² ≤ 1 and a solution to x + y = 2 ∧ 0 < xy, even
when a type witness must equal Box(x). A model of x² = 2 still
leaves the query undecided.
The example `infinite_intersection` explains the binder restriction.
Each comparison i(x² − 2) < 1 is strict, yet requiring it for **every**
integer i forces x² = 2. The two sorts in `Q2.separation` disagree on satisfiability.

## Scope

All algebraic hypotheses are explicit. The library does not construct
the complete real field. The current checker uses the conservative
guard. The extension for strict comparisons is a proposal in Lean.

The translation here operates on the Lean syntax. It uses full
polynomial expansion and the polarity of the resulting formula.
[Checker.query](../../../src/Checker.ml#L1643) also uses conservative
flags, including a summary of opaque declarations. A correct front
end can reject extra cases under `Facts.Conservative`. The proofs
do not verify the OCaml analyzer, declaration parser, emitted strings,
solver executable or resource limits. The named arithmetic fragment has
one world. The typed theorem uses its own syntax and handles discrete
data through the shared context. It does not implement the lattice
encoding or integrate with the typing derivations.

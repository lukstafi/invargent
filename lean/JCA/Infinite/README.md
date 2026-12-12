# Rational and unrestricted infinite trees give the same answers

Run `lake build JCA.Infinite` from the `lean` directory.

Fix any finite conjunction E of equations as a candidate answer,
including its extra variables. For each implication D ⇒ C of finite
conjunctions, [satisfies_iff](Transfer.lean) proves that E satisfies
consistency and relevance over rational trees exactly when it does
so over all ranked trees. Both domains include finite trees.
The proof works for arbitrary signatures and variable sets.

Consequently the set of answers is unchanged, even for an infinite
family of implications tested separately. The
[two-row reduction](../RationalWire/Infinite.lean) uses this theorem
to admit arbitrary trees. The clock argument needs rationality at the
replay step. An unrestricted answer can first be interpreted over the
rational domain, where its consistency and relevance still hold.

## A finite graph preserves a finite test

[Trees.lean](Trees.lean) describes a tree by the symbol present at each
finite address, with absent addresses outside the tree. A valid tree
unfolds into one symbol and the prescribed number of valid children.
[Coalgebra.lean](Coalgebra.lean) constructs the tree of any system of
constructor instructions, allowing infinitely many states.
`Tree.rational_iff` proves that the embedded rational trees are precisely
those that fit in finite tables closed under children.

Given a valuation in the unrestricted domain, ask for the truth values
of finitely many equations. [Agreement.lean](Agreement.lean) proves
`rational_witness`. One rational valuation gives the same truth value
to every equation, including the false ones.

1. Retain the values of all written subterms in one table. At each
   retained value, copy the root and point to the values of its children.
   Route any child outside the table to a common fallback state. The
   fallback uses a root from the given domain. When the domain is empty
   there is no input tree to approximate.
2. Every written constructor application now commutes with the
   [graph approximation](Approximation.lean). Equal values share a
   state, so true equations stay true.
3. For each false equation, choose a finite address of disagreement.
   Retain the subtrees encountered on both sides along that address.
   The graph preserves both observations there. Adding further values
   to the table cannot change them.

For consistency, apply the construction to a witness. For relevance,
apply it to a counterexample. In both cases the same table covers the
answer, the premise and the conclusion. The reverse passage just embeds
a rational valuation as an unrestricted one.

## A boundary example

[Counter.lean](Counter.lean) constructs a nonregular tree over one
constant and one binary constructor. Its right spine carries the unary
clocks 0, 1, 2, … on successive left branches. The clocks are pairwise
distinct, so this tree does not fit in a finite table.

One simultaneous countable system of equations can require this whole
spine. `countable_gap` proves that the system has an unrestricted solution
and no rational one. `finite_subfamily` proves that each of its finite
subsystems has a rational solution. The distinction matters because JCA
requires a finite conjunction as the answer, and it tests consistency
separately for each row.

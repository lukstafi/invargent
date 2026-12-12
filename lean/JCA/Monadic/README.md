# Monadic implications with separate witnesses

A ranked symbol is a constant or a unary letter. A pattern is a word
of letters followed by a constant or parameter. For example, write
`abc·x` for `a(b(c(x)))`. A row `D ⇒ C` requires one instance satisfying D
and requires C at every instance satisfying D. Different rows may use
different witnesses. The tuple of patterns must work for all the rows.

Run `lake build JCA.Monadic` in `lean/`. The names below are in
`JCA.Monadic`. Two proofs give different ways to remove the universal
test in a row. The first leads to one [polynomial reduction](../Direct/README.md).
The second gives a solver for the case of at most one unary symbol.

## The leaf graph

Fix the tuple and substitute its patterns into a row. Make one vertex
per parameter and one per distinct constant. Each premise equation
adds an undirected edge between the last vertices of its two sides.
[criterion](Criterion.lean) says the row holds exactly when

1. some single assignment satisfies D and C together, and
2. each equation in C has both ends in the same component of D.

For example, `ax = by` joins x to y even if `a ≠ b`. The first test
detects the inconsistency. Conversely, `x = y` can hold at a witness of
the empty premise but fails the second test. The proof assumes at least
two ground values.

To see why the tests suffice, take any second assignment satisfying D.
At each leaf compare the old value with the new value. Delete the longest
common prefix from the two words. Keep both remainders and the new final
constant. [Transport](Transport.lean) shows that prepending the same word
to the two values leaves this record unchanged. Each premise edge therefore
has the same record at both ends. Given the old value and the record, the
new value is unique. So equality at the joint witness persists across
every conclusion edge.

For necessity, suppose a conclusion joins two components. If both
contain constants, the joint witness forces those constants to be
identical and hence the components coincide. Otherwise choose a
component without a constant. Replacing the final constant throughout
that component by either of two ground values preserves D. At most
one choice preserves the conclusion.

## Elimination with a choice of orientation

[Names](Names.lean) uses at most n parameters for n coordinates.
[Leaves](Leaves.lean) checks each candidate list of leaves against the
prefix. At an input the pattern must be a bare parameter that occurs
nowhere earlier. Each output gets a word unknown shared by all rows.

[Emit](Emit.lean) consumes one premise equation at a time. If the leaves
of `u·x = v·y` agree, cancel them. Otherwise try binding x to `w·y`
and require `uw = v`. Here w is a new word unknown local to the row.
Try the reverse orientation as well when y is a parameter. A constant
can never be bound. Propagate each binding through the remaining
premise and conclusion. At the end, corresponding conclusion leaves
must agree and the remaining word equations must hold.

[reduction](Reduction.lean) proves that some resulting system is solvable
iff a valid prefix answer exists. [system_bound](Written.lean) gives
exactly E equations and at most N + E² tokens in **each** system, for E
input equations with N term nodes. There can be exponentially many
systems. [Solve](Solve.lean) takes any sound and complete word solver
and reconstructs answer equations. `oneLetter` supplies the
[integer solver](../Unary/README.md) when there is at most one letter.

## Kernel controls

[Controls](Controls.lean) asks for an output y after an input h.
At `h = a` require `y = g(a)`. At `h = g(a)` require `y = g(g(a))`.
The premises have no common witness. The solver returns the equations
`h = h` and `y = g(h)`. Changing the second requirement to `y = a`
makes the problem impossible. Lean checks both by reduction.
The [SAT replay](../Direct/replay.py) exercises the leaf graph on the
same pair.

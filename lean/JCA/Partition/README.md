# One implication over a monadic signature

[Instance.Three.reduction](Triples.lean) verifies the reduction in
[FSCD, Proposition on 3-Partition](../../../jca/paper/sections/one.tex) (`prop:partition`).
Run `lake build JCA.Partition` from `lean/`. All results are in
`JCA.Partition`.

Take positive weights of total mB, with 3m items and each weight strictly
between B/4 and B/2. The target has an answer exactly when the items split
into m triples of weight B. The target uses [HasPrefixAnswer](../Presentation.lean),
so the answer may use auxiliary variables. The proof passes through the
[term strategy theorem](../Strategy.lean). It assumes a ground tree, two
distinct symbols and arities at most one. Two constants suffice.

## The instance

Each of the m groups supplies B+1 universal inputs. Each item i supplies
wᵢ+1 existential outputs. All inputs precede all outputs. The premise
equates each item's first output with each of its remaining outputs.
The conclusion does the same for the inputs of each group.

[Instance.lean](Instance.lean) writes the constraints over numbered
coordinates. `prefix_shape` checks the two quantifier blocks.
`no_symbols` proves both sides of every equation are variables.
There are mB equations on each side of the implication and 2mB+4m prefix
coordinates under the 3-Partition promise. [Three.size](Triples.lean)
bounds their combined count by four times the sum of the weights and
the item count. This counts variable occurrences and binders up to a
constant factor. It leaves the cost of computing the lists and the
encoding of variable names open. The strong NP-hardness of 3-Partition
is an external premise of the paper.

[Source.lean](Source.lean) represents a partition by a function from
items to groups. Its load at j is the sum of the weights of items
mapped to j. A load of B forces exactly three members under the promise.
[Instance.reduction](Reverse.lean) also works with any number of positive
weights totalling mB when only the loads matter.

## Why the converse is tight

1. [Forward.lean](Forward.lean) numbers the units of weight in each group.
   A balanced assignment lets an item copy its group's first input and
   use a different remaining input for every unit. At every assignment
   the resulting premise and conclusion have the same truth value.
2. [Charge.lean](Charge.lean) follows a guided unification run. At the
   first disagreement a pivot makes its entire equation an identity,
   since no node on the path has a second child. To count pivots for one
   group, label the variables whose final image contains a particular
   residual variable. A pivot on such a variable consumes an equation
   whose final left side has the same label. The bound counts equation
   positions even if the same equation appears twice.
3. [Leaders.lean](Leaders.lean) reserves one input per group. Choose
   the unchanged input if there is one. Every other input changes since
   the unifier equalizes the whole group. These mB changes already use
   the entire budget, so the reserved input must be unchanged. Exactly
   mB pivots occur and every original equation has a group representative
   in its final value.
4. [Reverse.lean](Reverse.lean) reads off the representative in each
   item's common value. A monadic term cannot contain two distinct
   representatives. For group j the labelled bound charges its B changed
   inputs to equations of items assigned to j. The total weight mB forces
   all these lower bounds to be equalities. [Triples.lean](Triples.lean)
   also proves that all outputs of an item have the same constructor word
   and that the bodies determine the assignment independently of which
   unification paths were chosen.

## Boundary checks

[Instance.classify](Branching.lean) removes the arity restriction. The
generated instance has an answer exactly when the loads balance **or**
a symbol has arity at least two. A branching symbol can pack both lists
of inputs. Every premise equation then tests the entire conclusion.

[Cost.lean](Cost.lean) keeps the prefix and conclusion fixed and allows
the premise to be replaced by *any* constraint. In a monadic signature
the shortest successful premise has mB equations. The conclusion itself
attains the bound. If mB is positive and a branching symbol is available,
one of the original equations suffices and the empty premise fails.

[Controls.lean](Controls.lean) checks two groups of capacity 15. The list
4, 5, 6, 4, 5, 6 splits into two triples. The list 4, 4, 4, 6, 6, 6 cannot
make any odd sum. Lean proves that the latter target fails over two
constants and over a constant with a unary symbol, yet succeeds over
a constant with a binary symbol.

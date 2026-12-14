# One word system for a family of monadic implications

The [FSCD draft](../../../jca/paper/sections/conclusion.tex) (`sec:conclusion`, “Monadic signatures”) asks
whether joint constraint abduction over two or more unary symbols and
word equations reduce to each other in polynomial time. The two Lean
compilers give an affirmative answer in the operation model below.
They use **the same alphabet** in both directions. The forward compiler
also works with any order of universal and existential moves.

| Direction | Equivalence and work bound | Output |
|---|---|---|
| Monadic JCA with or without a prefix → words | [Front.reduction and plain_reduction](../Front/Compiler.lean), at most 1,291,008,584 (L+1)¹⁰ ticks | ≤ 11,604 (L+1)⁵ cells |
| Numbered words → plain JCA | [LowerRun.measured_fast](../LowerRun/Bridge.lean), at most 1,503L + 571 ticks | ≤ A + 68 + 168L units |
| Prefix → plain JCA | [Eliminate.many](../LowerRun/Eliminate.lean) composes the two, with degree 10 work | degree 5 |

The monadic signature has a constant. Supply a list of all its symbols,
of length A, and a list covering all rows. A row is a pair of conjunctions
D and C with its own witness for D. The list may be empty.
[Direct.size](Size.lean) counts two units per prefix coordinate, A, one
unit per row, one per equation and one per written term node.
[Direct.cells](Polynomial.lean) counts the available unknown slots,
equations and word tokens. L is the input count in the respective units.

The [meter](../DAG/Meter.lean) charges operations of explicit programs.
It assumes constant cost for index arithmetic, tests on individual
names and accesses to the prefix, signature and rows. Input terms are
written as trees. An implementation starting from shared input graphs
would have to account for unrolling. The counts leave out the cost of
solving the result, native execution time and the bit cost of indices.

## Construction

1. [Choose leaves](Choices.lean). With n coordinates it suffices to
   use n parameter names. For each coordinate choose exactly one
   parameter or constant. Inputs take a parameter that occurs nowhere
   earlier and have empty word. An output has a word unknown shared by
   all rows.
2. [Separate the constants](Witness.lean). By the [leaf graph
   criterion](../Monadic/README.md), each conclusion edge must lie
   inside a premise component and the whole row must have a joint
   witness. Check that no component contains two distinct constants.
   This discharges the constant part of the witness. Use the unique
   constant where there is one, and any constant elsewhere.
3. [Build the graph](Graph.lean). Add a vertex per coordinate and an
   edge to its selected leaf. This lets the premise edges refer to
   coordinates before the choices are known. The [reachability
   table](Reach.lean) starts at equality. At an enabled edge ab, x and y
   become connected if they already were or if x reaches a and y reaches
   b in either orientation. [Switches](Switches.lean) enforce both
   directions, so an assignment cannot invent extra connections.
4. [Supply words](Equations.lean). Give each row a fresh word for
   each parameter. A guarded copy appends that word to the shared
   coordinate word if the leaf is this parameter. A constant leaf
   contributes the empty suffix. Require the resulting word equations
   in both D and C. [guarded_iff](Guarded.lean) proves exactness.
5. [Remove the Boolean choices](../Words/README.md). Two different
   letters suffice to express clauses and guarded copies using word
   equations alone. [fromWords_ok](Answer.lean) decodes any solution
   of the numbered result to answer equations.

[Front.prepareRun](../Front/Prepare.lean) streams the clauses, links and
equations into lists in at most 584 (L+1)⁵ ticks. The [numbering
pass](../GuardRun/README.md) charges for the comparisons of structured
names. [Fast](Fast.lean) proves that a hash table gives the same indices.
The polynomial bound applies to the metered list algorithm.

## One unary symbol

In this case, use [integer lengths](../Unary/README.md) and guard the
bit comparisons directly. [prefix_sat](Reduction.lean) gives one
numbered 3-CNF for any prefix. This step also works with no letters
and at least two constants. [certificate](Answer.lean) and
[sat_size](Polynomial.lean) give at most 2,376 (L+1)⁵ clauses and three
bits per clause. [Fast.sound and complete](Replay.lean) prove that the
checker returns valid answer equations for any passing tape and that
some tape passes whenever an answer exists.

Given a letter, [prefix_single](Reduction.lean) takes the 3-CNF back
to one word system over that letter, with at most 66,528 (L+1)⁵ cells.
[tiny](Polynomial.lean) shows that words of length at most two suffice
in that output. The original answer can be much larger.

### The price of writing an answer

[short](Short.lean) bounds each original pattern by 2^(N+2E) nodes,
where N counts written term nodes and E counts equations. The exponent
omits the Boolean choices and all guarded copies.

[Doubling](Doubling.lean) starts at one letter and repeatedly concatenates
a word with itself. The [singleton construction](../Words/Single.lean)
takes 16 + 6n rows. Each premise and conclusion is one equation with at
most three term nodes. Every answer pattern needs 2ⁿ + 1 nodes at one
specified coordinate. Even allowing private names in the answer
equations, any shared graph for them needs at least 2ⁿ + 1 constructor
nodes. [projected_depth](../Certificate/Necessary.lean) proves the key
lower bound for any fixed projected value.

## Replay

From the repository root, with Lean, Python 3 and Z3 on PATH, run

```sh
python3 -B lean/JCA/Direct/replay.py
```

[Example](Example.lean) emits DIMACS for the two [independent-witness
controls](../Monadic/Controls.lean). The script asks Z3 for a model of
the 51,566-clause instance. Lean checks the bits, reconstructs
`h = h, y = g(h)` and rejects the truncated and all-zero tapes.
The changed conclusion makes the 49,954-clause instance unsatisfiable.
The negative Z3 verdict has an independent Lean proof by elimination.
Neither the parser nor the Z3 process participates in the proof.

To replay the two-letter compiler, run

```sh
cd lean
lake build JCA.Front JCA.Direct.Doubling
lake env lean --stdin <<'LEAN'
import JCA.Front
import JCA.Direct.Doubling
open JCA
#eval Front.Controls.counts Front.Controls.a
#print axioms Front.reduction
#print axioms Direct.Doubling.forced_graph
LEAN
```

[Controls](../Front/Controls.lean) reports 24 slots, 13 equations,
87 cells and 1,343 ticks for `a(k) = a(k)`. Replacing the right-hand
letter by b makes the output unsolvable.

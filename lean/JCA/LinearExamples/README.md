# One implication with independent blanks

Take the requirement `y = f(x)` under `∀x ∃y`. The answer `(p,f(p))`
covers both `(a,f(b))` and `(f(a),f(b))` when b is a blank. Complete b
with a in the first example and f(a) in the second. Within one example
the same name must denote the same tree. The tuple `(b,b)` would require
`b = f(b)`, which no finite tree satisfies. [Controls](Controls.lean)
proves all three claims and checks the equations returned by the solver.

[Round 36](../../../jca/agent-collab/round-36-linear-examples.md)
adds partial examples to the FSCD draft's
[one-implication question](../../../jca/paper/sections/one.tex) (`sec:one`).
A **linear example** uses each blank at most once across the whole tuple.
The number of examples can grow with the input.

## Statements

The namespace is `JCA.LinearExamples`.
[Question](Question.lean) defines `Plain D C es` and `Prefix U D C es`.
Both ask for a relation presented by equations, with the extra variables
projected away. Some tuple in the relation must satisfy D. Every tuple
in the relation that satisfies D must satisfy C. For each example the
relation must contain some completion. These completions need not
satisfy D. `Prefix` also requires validity under the specified quantifiers.
The predicate U picks the universal coordinates in prefix order.

* [`prefix_iff`](Question.lean) uses the draft's
  [prefix criterion](../../../jca/paper/sections/prelim.tex) (`lem:prefix`)
  to replace the presentation with a tuple pattern. Each universal
  coordinate must be a bare parameter absent from all earlier coordinates.
  [`plain_iff`](Question.lean) uses the all-existential prefix.
* [`certificate` and `plain_certificate`](Small.lean) prove that answer
  existence is equivalent to the existence of a passing tuple pattern
  within the graph bound below. [`equations_iff`](Presentation.lean)
  gives an answer by equations with one equation per public coordinate.
* [`solve_iff` and `plain_solve`](Solve.lean) prove the corresponding
  decisions by bounded search. The certificate and completeness
  results assume `Independent`, the linearity of every example.
  [`verify_iff`](Verify.lean) and [`solve_sound`](Solve.lean) allow
  repeated blanks too. A failed bounded search on a nonlinear example
  can be inconclusive.

These results use a ranked signature with a ground tree and two distinct
symbols. The graph bound needs an upper bound on arity. The executable
search takes a complete list of symbols, decidable equality on symbols
and blank names, and a decidable prefix predicate.

## How much of an answer must survive compression?

[Scan](Scan.lean) follows each example alongside the candidate answer.
At a blank it stops. At an answer parameter facing a specified symbol it
records the parameter and stops. At a matching constructor it records the
root and descends. [Track](Track.lean) combines these records.
[Linearity](../Restricted/Observe.lean) lets the completions at different
blanks combine into one assignment for the example.

[Names](Names.lean) keeps the inspected parameters and the bare roots
of coordinates. It fixes every other parameter at the value it took
in one witness to D. The relation can shrink. The witness still belongs
to it and each example can still be completed.

The next two steps adapt the
[FSCD appendix](../../../jca/paper/sections/appendix.tex) (`app:certificate`)
and the [shared graph proof](../Certificate/README.md).
[Retain](Retain.lean) protects the inspected terms together with the
instantiated syntax of D and C. [Marks](Marks.lean) includes immediate
child values because a protected constructor may border an uninspected
blank. [Depth](Depth.lean) shortens the witness while preserving the
paths that force the unifier's bindings. [Share](Share.lean) runs
unification again and [rebuilds](../Certificate/Generators.lean)
the unvisited subtrees using only variables from their original scopes.

## Polynomial bounds

Let n count public coordinates and w count nodes in a shared term
graph for D and C. Let v count all written nodes of the examples,
including every blank and repeated copy of a subtree. Let r bound
the symbol arities. [`bound`](Small.lean) gives the following counts.

| Quantity | Bound |
| --- | --- |
| Parameter names | m = n + v |
| Retained terms before unification | t = w + v |
| Depth of active premise values after shortening | L = (m + t(r + 1))(m + 1) |
| Terms retained for reconstruction | M = 2mL + t |
| Shared nodes for all coordinates | K = M + m + (Mr + m)(M + m + 1) |
| Shared nodes for the equation presentation | n + K |

[`degree_fixed`](Degree.lean) bounds n + K by
`(1 + bound 1 1 1 r) * (n + w + v + 1)^6`.
With r counted in the input, [`degree`](Degree.lean) gives
`5929 * (n + w + v + r + 1)^9`.

## Replay

From the Lean project directory, run

```sh
lake build JCA.LinearExamples
lake env lean --stdin <<'LEAN'
import JCA.LinearExamples
open JCA.LinearExamples JCA.LinearExamples.Controls
#eval width 2 good
#eval budget letters [] goal good
#eval (find letters first [] goal good).map Prod.fst
#eval (solve letters first [] goal good).map List.length
#eval (solve letters first [] goal clash).isSome
#eval verify first [] goal separate body
#eval verify first [] goal repeatBlank body
#print axioms emitted
#print axioms solve_iff
LEAN
```

The positive pair allows nine names. The worst-case height budget is
27,457,599. [Search](Search.lean) starts at zero and finds the tuple
at height two. [`emitted`](Controls.lean) checks the exact two equations
`x = x` and `y = f(x)`. The sample `(a,f(f(b)))` fails the
[initial screen](Screen.lean). Splitting `(b,b)` into two independent
blanks changes rejection to acceptance. Making y universal instead of x
passes the screen but rules out every answer, since y could then be a.

The solver [deduplicates](../Decision/Graph.lean) the written terms of
D and C to set its budget. [Height](Height.lean) turns graph size into a
height limit. Enumerating trees up to that height can be expensive.
The polynomial bounds above measure certificate size.

## Related results

* [SampleDAG](../SampleDAG/README.md) verifies witness tapes on shared
  graphs and checks linearity. Its size measure includes the signature,
  equations and sample headers. It gives separate polynomial bounds for
  witness bits and verification work.
* [BitPins](../BitPins/README.md) proves the ordinary lower reduction in
  Round 36 from 3-Partition. [PureRun](../PureRun/README.md) generates an
  instance with one complete sample when some symbol has positive arity.
* [FixedSamples](../FixedSamples/README.md) gives a polynomial algorithm
  for the ordinary problem over constants with fixed alphabet size and
  fixed sample count.
* [Repeated](../Repeated/README.md) treats the
  [Round 35](../../../jca/agent-collab/round-35-required-example.md)
  boundary. On branching signatures one repeated blank in a fixed
  example suffices for a halting reduction with a prefix.
  [Unbounded search](../Repeated/Semi.lean) covers arbitrary sharing.
  [Twice](../Twice/README.md) rules out polynomial graph bounds for
  the ordinary problem with at most two occurrences per blank on a
  signature with a constant and two distinct unary symbols.

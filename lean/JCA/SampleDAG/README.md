# Checking one implication with independent examples

[Round 36](../../../jca/agent-collab/round-36-linear-examples.md) asks
for an answer that contains a ground completion of every example.
A blank may occur once across a tuple. Another tuple can reuse its name.

[`prefix_classifier` and `plain_classifier`](Classifier.lean) prove
that some witness tape passes exactly when the examples are linear
and an answer exists. The signature is finite, with a ground tree and
two distinct symbols. The [small certificate](../LinearExamples/Small.lean)
bounds the number of gates needed for completeness.

## What the verifier reads

* [A candidate](Tuple.lean) has one root per coordinate. For each
  universal, the root must be a bare parameter absent from all earlier
  coordinates. Other parameters may occur in existential coordinates.
* [Splicing](Implication.lean) replaces the question's variable gates
  with candidate roots. The [graph checker](../DAG/README.md) tests
  consistency of the premise and entailment of the conclusion.
* [Each example](Match.lean) gets a fresh consistency test. It equates
  corresponding roots in two tables with disjoint namespaces. A
  parameter may take different values in different examples.
* [Encoding](Encode.lean) gives every written occurrence a cell.
  A blank carries the index of its first occurrence in the same
  example. [Linearity](Linearity.lean) compares each blank's index
  with its own address. This test relies on the written encoding.
  [Matching alone](Check.lean) handles repeated names too.

The [tape](Wire.lean) contains the gate count, the gates and the roots.
Numbers use unary coding. No tree expansion enters the graph checks.
For n coordinates and v written example nodes, the candidate has
n + v parameter slots. Let L count coordinates, implication equations
and term nodes, examples and their written nodes, signature symbols
and maximum arity. The bounds use powers of L + 1.

| Quantity | Degree |
|---|---:|
| Candidate gates | 9 |
| [Storage slots](Size.lean) including child pointers and roots | 10 |
| [Witness bits](BitDegree.lean) | 19 |
| [Work on every tape](Validate.lean) | 73 |

The [meter](../DAG/Meter.lean) counts graph tests, list visits,
setup, parsing and header checks with unit-cost index operations.
It starts from the typed question and encoded examples. Constructing
those tables from terms, finding a witness and machine costs lie
outside the work bound.

## Replay

From the Lean project directory, run

```sh
lake build JCA.SampleDAG
lake env lean --stdin <<'LEAN'
import JCA.SampleDAG
open JCA.SampleDAG JCA.SampleDAG.Controls
#eval bits
#eval strict bits
#eval strict (bits.take 5)
#eval validate arity late Q rows bits
#eval validate arity early Q repeated bits
#eval replay arity early Q repeated bits
#print axioms prefix_classifier
LEAN
```

[The copy test](Controls.lean) asks for x = y with examples (z,a)
and (z,b). The six-bit tape assigns both roots to one parameter.
With x universal it passes in 9,005 ticks. Truncating the tape or
making y universal fails. Replacing the rows by (z,z) and (a,a)
triggers the linearity check in 18 ticks. The same tape still gives
a completion of both rows when replayed without that restriction.

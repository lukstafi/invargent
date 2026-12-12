# Linear examples without a prefix

[BitPins.every_signature](Reduction.lean) verifies the lower reduction in
[Round 36](../../../jca/agent-collab/round-36-linear-examples.md#np-hardness-even-without-a-prefix).
Fix a signature with a ground tree and two distinct symbols. Two constants
suffice. Take 3m positive weights of total mB, each strictly between B/4
and B/2. The generated [Plain](../LinearExamples/Question.lean) instance
has an answer exactly when the items split into m triples of weight B.
Strong NP-hardness of 3-Partition is an external premise.

The single [implication](../Partition/Instance.lean) uses only variable
equalities. Its premise equates the w+1 outputs of each item of weight w.
Its conclusion equates the B+1 inputs of each group. Write n = m(B+1).

* The first example assigns a constant a to every coordinate. Each answer
  coordinate must therefore be a or a bare parameter.
* [samples](Samples.lean) numbers inputs from 1 to n. Each further example
  pins one bit at every input. Zero means a and one means a fixed second
  tree. Each output is a separate blank. There are d further examples,
  where d is the least integer with n < 2^d.
* With a constructor of arity r > 0, [Spine.every_signature](SpineSize.lean)
  needs just **two examples** in total. The second pins input i to a spine
  of i steps, filling side branches with a. Its pins have 1+ir nodes each.
  The whole instance uses at most 12u+2+u(u+1)r/2 units of written size,
  where u is the sum of weights plus the item count.

## What the examples force

An input's profile lists its pins after the first example. [force_iff](Exact.lean)
says the examples alone force distinct bare input parameters exactly when
profiles are pairwise distinct and none is all a. With q distinct pins
including a, k probes can force this property iff **n < q^k**
([threshold](Threshold.lean)).

For this implication, **n ≤ q^k suffices**. [distinct_iff](Reverse.lean)
allows one all-a profile. Replace every constant occurrence in the answer
by the same new parameter. In each Boolean assignment send its value to a
and the other value to the second tree. Both sides of the implication
test only equality, so this injective relabelling preserves the test.
The [binding count](../Partition/README.md#why-the-converse-is-tight) over
two constants recovers a partition. Conversely, a partition gives a
[copying answer](Forward.lean) covering all the probes.

The weak inequality is sharp for pairwise distinct profiles. It gives
no general minimum on examples for deciding a partition. A different
[implication](../GroundPin/Reduction.lean) uses a single complete example
on inhabited signatures with a positive arity.

## Metered bit construction

[Emit.run](Run.lean) takes m, B and a list of weights. It writes two edge
lists and a rectangular table of pin or blank tags. [Packet](Packet.lean)
checks every endpoint and decodes to the original one-based construction.
[Emit.measured](Bounds.lean) bounds work by 24(u+1)(d+1) ticks, at most
24(u+1)². [Emit.linear_work](Bounds.lean) gives s ≤ ticks ≤ 12s+11 for s
cells counting coordinates, three cells per edge, example headers and tags.
Expanded tree size is bounded separately in [Size](Size.lean).

The [meter](Meter.lean) charges index arithmetic, bit operations,
branches, list visits and allocation at fixed rates. The bound excludes
input validation, decoding, machine bit costs and solving the output.
The zero-based and spine variants have no work meter here.

## Replay

Run from the Lean project directory.

```sh
lake build JCA.BitPins
lake env lean --stdin <<'LEAN'
import JCA.BitPins
open JCA.BitPins.Controls
#eval stats 0 15 []
#eval stats 2 15 [4,5,6,4,5,6]
#eval stats 2 15 [4,4,4,6,6,6]
#check generated
#check five_distinguish
LEAN
```

[Replay](Replay.lean) checks both 68-coordinate packets with 30 equations
on each side, seven examples, 731 cells and 5,819 ticks. The first list
splits and the even weights in the second cannot sum to 15. With 32 inputs,
[Controls](Controls.lean) proves that five zero-based probes plus the first
example still distinguish the two cases. Five bit probes cannot force
freshness. Keeping only one of the original six probes lets the negative
instance pass with [one shared parameter](OneBit.lean).

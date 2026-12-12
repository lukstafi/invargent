# Generating one complete example

[PureRun.measured](Run.lean) generates the [PurePin reduction](../PurePin/Reduction.lean)
over numbered coordinates. The generated [Plain](../LinearExamples/Question.lean)
instance has an answer exactly when the input admits a partition into
triples. There is no quantifier prefix. The single implication uses only
variable equalities. Its two sides have disjoint variables and the same
number of equations. The one example is fully ground.

The source gives m groups of capacity B and 3m positive integer weights
of total mB, each strictly between B/4 and B/2. Let u be the sum of
weights plus the item count. Fix a constant and a constructor of arity
r > 0 with any distinguished argument. A spine of height i has i copies
of this constructor along that argument. All other branches and the tip
are constant.

## Three output formats

Each generator takes m, B and a list of weights. The two term writers
also take the chosen symbols and distinguished argument. Each returns a
[DAG.Run](../DAG/Meter.lean) with a result and a work count.

| Generator | Output | Cells at most | Ticks at most |
|---|---|---:|---:|
| [run](Run.lean) | Edge lists and heights | 10u + 3 | 37u + 27 |
| [Shared.run](Shared.lean) | Edge lists, root indices and a DAG table | (15 + 5r)u + 5 | (100 + 40r)(u + 1) |
| [Flat.run](Flat.lean) | Edge lists and explicit constructor words | (10 + 10r)(u + 1)² | (100 + 50r)(u + 1)² |

[Order](Order.lean) places each item center next to its tips. [Shape](Shape.lean)
checks the bijection with the original ports, the edge endpoints and the
example restrictions. [Bridge](Bridge.lean) transports the placement
criterion across the numbering. There are 2u + 1 coordinates. The compact
format counts a coordinate and a height per slot, one example header and
three cells per edge. The hub at index zero has implicit height zero.

### Sharing is optimal for this sample

[peak_eq](Heights.lean) gives the tallest spine height H = 2m(2B + 1) + B
for nonzero m. For m = 0 it gives H = 0. [Shared.optimal](Optimal.lean)
proves that any term DAG denoting these sample trees needs at least
H + 1 gates and 1 + H(1 + r) gate labels and child pointers combined.
Follow the tallest spine through the distinguished argument. Each shorter
spine occurs along the way and has a different height.

[Shared.attains](Optimal.lean) meets both bounds. Index i denotes height i.
The shared format adds the last index and the full
[DAG.Table](../DAG/Tables.lean) to the compact packet.
[Table](Table.lean) proves unique denotation and decreasing pointers.

### Writing every occurrence

[Flat.line](Writer.lean) emits constructor symbols in prefix order.
[Prefix](Prefix.lean) proves unique reading of a tree and the remaining
suffix for arbitrary ranked trees. [Flat.correct](Document.lean) recovers
the decision problem from the strings and edge lists alone.

The explicit size W counts coordinates, three cells per equation, one
example header and every constructor occurrence. [Original](Original.lean)
proves W equals the cost in the original port order. The target spines
alone force quadratic size. [Flat.measured](Flat.lean) gives
u²r ≤ 9W and W ≤ ticks.

The bounds charge unit index arithmetic, symbol and signature access,
tests, list visits, allocation and array pushes with reserved capacity.
The shared meter reserves a full branch fee for the base gate. The counts
exclude promise checking, decoding, solving, machine bit costs and stack
use. Strong NP-hardness of 3-Partition is external.

## Replay

Run from the Lean project directory.

```sh
lake build JCA.PureRun
lake env lean --stdin <<'LEAN'
import JCA.PureRun
open JCA.PureRun.Controls
#eval compact 2 15 [4,5,6,4,5,6]
#eval shared (kit 0) 2 15 [4,5,6,4,5,6]
#eval flat (kit 0) 2 15 [4,5,6,4,5,6]
#eval compact 2 15 [4,4,4,6,6,6]
#eval shared (kit 1) 2 15 [4,4,4,6,6,6]
#eval flat (kit 1) 2 15 [4,4,4,6,6,6]
#eval pointers
#check distinction
LEAN
python3 -B JCA/PureRun/check_ir.py
```

[Controls.distinction](Controls.lean) proves acceptance of the first list
and rejection of the second in both formats for any allowed signature.
Both have 73 coordinates, 32 equations per side and 140 shared gates.

| Example and arity | Shared cells | Shared ticks | Explicit cells | Explicit ticks |
|---|---:|---:|---:|---:|
| Accepted, unary | 619 | 3,895 | 4,360 | 41,589 |
| Rejected, binary | 758 | 5,015 | 8,383 | 61,709 |

The controls also cover zero groups and a ternary spine through the
middle child. The optional [Python check](check_ir.py) inspects selected
calls and closures in Lean 4.19 generated C. It depends on compiler
naming and cannot see every inlined or indirect call.

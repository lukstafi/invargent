# Compiling two plain implications

[PairWords.reduction](../PairWords/Reduction.lean) encodes arbitrary word
systems with one implication and one required example. [Layout](Layout.lean)
assigns every coordinate an index. [Bridge](Bridge.lean) proves that the
numbered packet has an answer iff the source has a solution. Its theorem
`restrict` also transports a tuple of answer patterns back to the used
coordinates. The empty conclusion of the second row is built into `Packet.C`.

## From word equations

The target signature has a constant, two distinct unary symbols g and b,
and no branching symbols. [Fixed.words](Fixed.lean) uses exactly these
three symbols for every numbered source alphabet. [Code](../PairWords/Code.lean)
writes letter i as gg followed by i+1 copies of b. [Fixed.roundtrip](Roundtrip.lean)
sends the packet back through the upper compiler and preserves solvability.

Let N count variable slots, equations and word tokens on both sides.
For an alphabet `Fin d`, put L = N+d. For an arbitrary alphabet,
[measured_fast](Measured.lean) requires an injective numbering bounded
by d with constant-time access. [Listed.run](Listed.lean) charges a
length pass and an equality search per coded letter in a supplied list
of length d. It accepts repeated entries. The symbol projection must
be injective, and the list must contain every source name.

| Quantity | [Lower bound](Lower.lean) | Upper bound |
|---|---:|---:|
| [Shared ticks](Work.lean) | (N+1)³ | 559,527 (L+1)³ |
| Shared ticks with list searches | (N+1)³ | 559,530 (L+1)³ |
| [Ticks including explicit output](Flat.lean) | (N+1)⁵ | 13,094,470 (L+1)⁵ |
| [Written size](Size.lean) | (N+1)⁵ / 6 | A + 1,566,867 (L+1)⁵ |

A is the length of the target signature list. The bounds on explicit
output use `Flat.run`, which takes a supplied metered lookup. It writes
each term as a list of letters followed by a leaf. `Flat.roundtrip`
proves exact recovery of the packet. `Flat.size_encode` identifies the
written size with [Direct.size](../Direct/Size.lean).

[Counts](Counts.lean) gives exact dimensions. For m variable slots,
e equations and t tokens there are k = t+3e gates, n = m+5k+1 groups
and P = n(n+1)(n+2)/2 ports. The output reserves 2n + 2n²(n+2)
coordinate slots and writes 3P + 6k equations. [Markers](Markers.lean)
handles the first two ports separately and extends the preceding suffix
one node at a time for the rest. Writing out all those suffixes gives
the fifth power. These lower bounds concern this construction only.

## Eliminating a quantifier prefix

[Eliminate](Eliminate.lean) composes [Front.execute](../Front/Compiler.lean)
with the two-row compiler. The source also needs a monadic signature
with a constant and two distinct unary symbols. The target can use
different symbols. Supply complete lists of source symbols and rows,
decidable equality on both types and a decidable prefix.

For L equal to the input family's `Direct.size`, `Fixed.prefix_reduction`
and `Fixed.plain_reduction` prove equivalence, at most
`Eliminate.workFactor * (L+1)^15` ticks and output size at most
`3 + Eliminate.spaceFactor * (L+1)^25`. [Fixed.written_reduction](Fixed.lean)
includes writing every letter. Its work bound is `Flat.fullFactor * (L+1)^25`.

The [meter](../DAG/Meter.lean) assumes unit costs for symbol and index
operations, array reads, access to the signature, rows and prefix, and
allocation of nodes with shared children. It leaves machine time,
bit complexity, stack use and the cost of solving the output open.

## Replay

Run from the Lean project directory.

```sh
lake build JCA.PairRun
lake env lean --stdin <<'LEAN'
import JCA.PairRun
open JCA.PairRun.Controls
#eval explicit empty
#eval explicit unit
#eval report (ordered true)
#eval report (ordered false)
#eval report (cycle false)
#eval report (cycle true)
#eval (searched true).ticks
LEAN
python3 -B JCA/PairRun/check_ir.py
```

[Controls](Controls.lean) reports groups, slots, equations and shared
ticks. The first two runs also give total ticks with explicit output and
written size. Even the single equation ε = ε writes 350,150 cells.

| Input | Groups | Slots | Equations | Shared ticks |
|---|---:|---:|---:|---:|
| Empty | 1 | 8 | 9 | 667 |
| ε = ε | 16 | 9,248 | 7,362 | 297,281 |
| 02 = 02 or 02 = 20 | 36 | 98,568 | 75,966 | 3,012,657 |
| X = X | 27 | 42,336 | 32,916 | 1,310,717 |
| 0X = X | 32 | 69,696 | 53,892 | 2,140,368 |

`order_iff` proves acceptance for the first ordering and rejection for
the reversal, over a three-letter source alphabet. The search version
uses 3,012,670 ticks. The optional [Python check](check_ir.py) checks
selected calls and closures in Lean 4.19 generated C. It depends on
compiler naming and cannot detect every indirect or inlined call.

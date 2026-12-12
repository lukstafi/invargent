# Writing three plain implications

[Groups.reduction](../Groups/README.md) simulates a system of word
equations with three plain implications over the original signature.
The signature has a constant, distinct unary letters g and b, and no
branching symbols. The third implication requires a witness and has an
empty conclusion. Two implementations in `JCA.GroupRun` produce the
same numbered rows.

* [measured](Measured.lean) proves that the [packet](Packet.lean)
  produced by `run` has a joint answer iff the input system has a solution.
* [Flat.measured](Unfold.lean) proves the same result for `Flat.run`.
  It writes out each term as a list of letters followed by a leaf.
  The writer prepends equations to each page. `Flat.roundtrip` shows
  that reversing each page and rebuilding terms recovers the exact packet.

## Counts and meter readings

Let m count the input variable slots, e the equations and t the word
tokens on both sides. Then `Direct.cells` is L = m + e + t. Write A for
the length of the supplied signature list. The lower bounds apply to
these specific implementations.

| Quantity | Lower bound | Upper bound |
|---|---:|---:|
| [Shared ticks](Shared.lean) | (L+1)³ | 90,088 (L+1)³ |
| [Ticks including explicit output](LowerBound.lean) | (L+1)⁵ | 436,539 (L+1)⁵ |
| [Unfolded size](Size.lean) | (L+1)⁵ / 6 | A + 43,305 (L+1)⁵ |

[Counts](Counts.lean) gives n = m + 2(t+3e) + 1 groups and
P = n(n+1)(n+2)/2 ports. With r product gates the three implications
contain exactly 5P + 2r equations. [Layout](Layout.lean) reserves
n + 2n²(n+2) coordinates. Shorter groups leave some slots unused.
`convert_iff` proves that these spare slots preserve answer existence.

[The renderer](Render.lean) reads an array of gates and writes each
row directly onto its tail. For group i it shares one signal across
the ports. Each successive [tag](Tags.lean) gʲ b gⁱ b adds one unary
node above the previous tag. The meter charges for every port. Writing
out the tags also charges for all j copies of g. [tags_lower](LowerBound.lean)
sums these lengths over the groups. `Flat.size_encode` identifies the
written size with [Direct.size](../Direct/Size.lean).

## Compiling a family with a prefix

[Eliminate.execute](Eliminate.lean) passes the numbered equations from
[Front.execute](../Front/README.md) to `run`. `Eliminate.prefix_reduction`
and `Eliminate.plain_reduction` preserve answer existence and bound work
by `Eliminate.workFactor * (L+1)^15`. Here L is the original family's
`Direct.size`. The output size is at most `Eliminate.spaceFactor * (L+1)^25`.
[Flat.execute](Explicit.lean) also writes out the letters. Its corresponding
theorems use `Flat.fullFactor * (L+1)^25` for work and the same size bound.
Both paths require complete symbol and row lists, decidable equality on
both types and a decidable prefix. [roundtrip](Roundtrip.lean) checks
that the shared packet can itself feed the upper compiler.

[DAG.Work](../DAG/Meter.lean) counts primitive operations. The bounds
assume unit costs for symbol and index operations, array reads, access
to the signature, prefix and rows, and allocation of a node with shared
children. The theorems concern these counters. Machine instructions,
bit complexity, stack use and solving the output lie outside the model.

## Replay

Run from the Lean project directory.

```sh
lake build JCA.GroupRun
lake env lean --stdin <<'LEAN'
import JCA.GroupRun
open JCA.GroupRun.Controls
#eval compareRuns ([] : JCA.Words.System _ (Fin 0))
#eval compareRuns (literal g)
#eval compareRuns (literal b)
#eval compareRuns (cycle false)
#eval compareRuns (cycle true)
LEAN
python3 -B JCA/GroupRun/check_ir.py
```

[Controls](Controls.lean) proves the acceptance and rejection cases.
The empty system still generates the group for the spare name.

| Input | Groups | Slots | Equations | Shared ticks | Explicit ticks | Size |
|---|---:|---:|---:|---:|---:|---:|
| Empty | 1 | 7 | 15 | 715 | 1,174 | 76 |
| g = g or g = b | 11 | 3,157 | 4,290 | 173,969 | 727,124 | 75,463 |
| X = X | 12 | 4,044 | 5,464 | 221,003 | 1,011,054 | 106,849 |
| gX = X | 14 | 6,286 | 8,404 | 339,226 | 1,845,973 | 200,920 |

The optional [Python check](check_ir.py) follows named calls and
closures in Lean 4.19 generated C for the four entry points. It flags
selected reference traversals and unexpected list scans. It depends
on compiler naming and cannot detect every indirect or inlined call.

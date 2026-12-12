# Metered reduction from word equations to joint abduction

Run `lake build JCA.LowerRun` in `lean/`. The declarations below live in
`JCA.LowerRun`. The [word reduction](../Words/README.md) supplies the
marker argument. This compiler writes an indexed instance for the
[deterministic compiler in the other direction](../Front/Compiler.lean).

## Result

A signature has a constant and a unary letter. For the equivalence,
all symbols have arity at most one. The source alphabet is the set of
unary letters. Write `A` for the length of the supplied signature list.
Each row needs its own witness, as in [HasAnswer](../Answers.lean).

[measured_fast and measured](Bridge.lean) prove that the computed instance
has an answer iff the input word system has a solution. They also bound
the meter readings and the output size in [Direct.size](../Direct/Size.lean).

| Compiler | Input size L | Work bound | Output size bound |
|---|---|---:|---:|
| [fast](Fixed.lean) | `Direct.cells` counts name slots, equations and word tokens | 1,503L + 571 | A + 68 + 168L |
| [run](Work.lean) | `size` counts equations and word tokens | 3L(48L + 15) + 1,911L + 572 | A + 68 + 216L |

`fast` takes a system whose names belong to `Fin m`. It keeps the
original indices and assigns each new suffix name an offset past them.
[emit_limit](Fixed.lean) bounds the offset by the number of gates.
`run` allows any type with decidable equality. [Lookup](Lookup.lean)
numbers each gate name by its first occurrence in the support list.
This search accounts for the quadratic term. Both variants reserve an
unused slot so that the indexing function is total even on an empty input.

[Instance](Instance.lean) stores the coordinate list, a row array and
a list of all row indices. The two constraint families `p.D` and `p.C`
read the array directly. [Draw](Draw.lean) reserves two coordinates
for the markers and four per word index. A row contains at most two
equations and five term nodes in total. [materialize_iff](Semantic.lean)
proves that the resulting array has an answer iff the original rows do.
[roundtrip](Bridge.lean) sends the output of `fast` back through
`Direct.many` and preserves solvability when two distinct unary letters
and a complete list of symbols are supplied.

## Eliminating a prefix

[Eliminate.many](Eliminate.lean) composes `Front.execute` with `fast`.
The first stage translates the quantified problem to one numbered
word system. The second reads that system and emits a plain JCA instance
over the same signature. Existence of a plain answer to the output
is equivalent to existence of a valid answer under the input prefix.
This assumes a complete list of symbols and row indices, decidable
equality on both, and two distinct unary letters.

For `L = Direct.size alphabet is D C`, the two stages together take at
most `Eliminate.total * (L+1)^10` ticks. The output has size at most
`Eliminate.space (Direct.manyBound 1) * (L+1)^5`.
`Eliminate.execute` returns the instance and the sum of both readings.
`Eliminate.run` packages that computation as [DAG.Work](../DAG/Meter.lean).
`Eliminate.single` proves the analogous equivalence and output size
bound with `Direct.single` for a signature with exactly one unary symbol.
Its work bound charges only the second stage.

## Reading the meter

[Meter](Meter.lean) counts list visits, branches, constructor allocation,
index operations and primitive name comparisons at unit cost.
[Normalization](Normalize.lean) charges for both length scans and
construction of all suffix gates. [Compact](Compact.lean) charges for
each name lookup. [Render](Render.lean) charges 64 ticks per fixed row
template and separately meters the scans that assemble rows.
[Instance.pack](Instance.lean) charges for both index lists and laying
out the row array. The proof checks the readings against the polynomial
bounds under these charges. Native instruction counts, the bit costs of
indices, stack space and the work of solving either problem are outside
the model. Complex user-defined equality procedures would require a
separate comparison cost.

## Replay

[Controls](Controls.lean) uses the pair of equations `X=ab`, `X=ab`.
Swapping the letters in only the second equation makes it unsatisfiable.
The two compilers and the round trip preserve the distinction. The kernel
also checks the sizes and ticks below.

```sh
lake env lean --stdin <<'LEAN'
import JCA.LowerRun
open JCA.LowerRun.Controls
#eval ((numbered true).result.n, (numbered true).result.rows.size, (numbered true).ticks)
#eval ((searched false).result.n, (searched false).result.rows.size, (searched false).ticks)
LEAN
```

The results are `(58, 84, 6923)` and `(94, 129, 11518)`.

[PrefixControl](PrefixControl.lean) pins the only coordinate to a
constant. The erased problem has an answer for an existential coordinate
and none for a universal coordinate. This example generates over 97,000
rows. The recursive scans exceed the default interpreter stack during
replay. The following command gives Lean a larger thread stack.

```sh
lake env lean -s 262144 --stdin <<'LEAN'
import JCA.LowerRun
open JCA.LowerRun.Controls
#eval report false
#eval report true
LEAN
```

| Input prefix | Coordinates | Rows | Direct.size | Total ticks |
|---|---:|---:|---:|---:|
| Existential | 67,686 | 97,539 | 727,196 | 23,891,087 |
| Universal | 67,822 | 97,736 | 728,659 | 23,998,827 |

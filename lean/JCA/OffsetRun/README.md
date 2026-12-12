# Two plain rows for one-letter problems

Import `JCA.OffsetRun` and open its namespace.
Start with [Coupled.three_sat](CoupledSAT.lean).
Its output has one ordinary implication and one example with an empty
conclusion. The target needs a constant and a unary constructor. Every
constructor must have arity at most one. Extra constants and unary
constructors are allowed.

| Source | Metered computation | Theorem | Degree in source size |
| --- | --- | --- | --- |
| One-letter word equations | `Coupled.execute` | [Coupled.compiled](CoupledFourth.lean) | 4 |
| Three literals per clause | `Coupled.satExecute` | [Coupled.three_sat](CoupledSAT.lean) | 4 |
| Monadic JCA with a quantifier prefix | `Coupled.prefixExecute` | [Coupled.prefix_reduction](CoupledPrefix.lean) | 20 |
| Ordinary monadic JCA | same, with `U := fun _ => False` | [Coupled.plain_reduction](CoupledPrefix.lean) | 20 |

Each computation returns a pair. The first component is a numbered
[Output](Output.lean). Its predicate `Yes` is `HasAnswer` on the two rows.
The second component counts work. Each theorem bounds work and written
output size, then gives the equivalence with the source. Output size
includes an additive term for the supplied target alphabet.

The word input uses `Fin m` variables and an inhabited subsingleton letter
type. [Direct.cells](../Direct/Polynomial.lean) counts the variable range,
equations and symbol occurrences. For 3-SAT the input size is the number
of clauses. Variables have natural-number names. The prefix and ordinary
inputs use [Direct.size](../Direct/Size.lean). They need a monadic source
with at most one unary constructor, an `Alphabet` witness, and lists covering
the source symbols and row indices. Equality on those types and the
universal-coordinate predicate are decidable inputs.

For a target with just one unary constructor, [Output.verified](Certificates.lean)
also gives a Boolean certificate characterization of any output in this
format. For written size B, a positive instance needs at most
`3 * Direct.satBound 1 * (B+1)^5` bits. `Output.verification_work` bounds
the checker by `BitRun.verifyBudget 1 * (B+1)^10` ticks on every bit list.
The checker needs the rows, the bit list and the target alphabet. The
characterization assumes the alphabet lists every symbol and equality
on symbols is decidable. The reduction
starts at 3-SAT. Its usual NP-hardness is an external premise.

For explicit lists of letters ending in constants or numbered variables,
use [Coupled.flatSAT or Coupled.flatPrefix](CoupledFlat.lean).
[Flat.exact](Document.lean) proves that decoding recovers the original
equations in order. The writer adds eight ticks per equation or pattern
node, plus seven ticks. Written size and both polynomial degrees stay
the same. [The empty control](FlatControls.lean) uses 1,770 compiler
ticks and 1,447 writing ticks.

## Where the shorter labels come from

The [two-witness argument](../Offsets/README.md) compares node counts at
a low witness a and an example b. Write |t| for the number of unary
constructors in t. In each group i set

    zᵢ = |b(Zᵢ)| − |a(Zᵢ)|
    yᵢ = |b(Yᵢ)| − |a(Zᵢ)|
    vᵢ = |b(Hᵢ)|.

For every positive label tᵢⱼ, [Offsets.coverage](../Offsets/Decode.lean)
proves that vᵢ + tᵢⱼ is some zₓ or some yₓ + tₓᵤ. The decoder needs vᵢ = yᵢ.

[Coupled.glue](CoupledGates.lean) adds one equation to the example per
group. At a product with left factor x, the low test already imposes
Zᵢ = Zₓ. Put Zᵢ = Yₓ in the example. At every other group, put Zᵢ = Yᵢ.
Thus each auxiliary value zᵢ equals a translated origin yₓ.
The [forward witness](../Offsets/Encode.lean) satisfies these equations.

Take a prime p greater than 2n+1 for n groups. Number groups from zero
and explicit ports from one through 2n+1. The positive labels are

    tᵢⱼ = 2p j + ((i+1) j² mod p).

An origin yₓ is the missing j = 0 point of the translated curve. By
[Curve.three](Curves.lean), three matches force the same curve in the same
position. The high digit fixes the horizontal displacement. Cancelling a
nonzero port difference gives equality of the two secant slopes modulo p.
Two such equalities fix the coefficient and then the displacement.
Each wrong translate therefore covers at most two points. The 2n+1
explicit ports force a correct match among n translates. See
[Coupled.fits](CoupledCover.lean) and [Coupled.backward](CoupledGates.lean).

The [coverage bounds](Bounds.md) explain why this construction attains
the best possible degree for its decoding rule. At the minimum number
of ports, both rules need fifth-degree total length. Extra ports bring
the minimum degree down to four.

## Exact counts and running the small controls

The word normalization produces one group per numbered coordinate and
one per gate. With m initial variables, e equations and s symbol
occurrences, the count is `n = m + 2(s + 3e) + 1`.
The [3-SAT encoder](../BitRun/README.md) uses 10k coordinate slots,
4k equations and 14k symbols for k clauses. This gives n = 62k+1.

Write M = n(2n+1) and W = 3n+2M. [Layout](Layout.lean) puts three groups of
n coordinates, M markers and M copies into `Fin W`. The four rectangular
layers contribute 12M cells plus twice the total label length T.
The [exact size](CoupledSize.lean) after compiling k clauses is

    alphabet length + 2W + 2 + 12M + 2T + 6n + 64k.

Use [Coupled.forecast_run](CoupledSAT.lean) to replace the written size
with a scalar expression. [Tally](Tally.lean) sums the grid in a pair of
tail-recursive loops. The following counts include two alphabet symbols.

| Clauses | Original | Short | Curve with padding | Coupled |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 191 | 377 | 7,382 | 202 |
| 1 | 8,195,413,845,504,653 | 34,736,009,761 | 4,438,425,308 | 269,486,206 |
| 2 | 1,938,008,624,835,180,507 | 1,038,189,900,133 | 65,360,785,976 | 4,072,526,094 |

The full compiler smoke test uses the empty formula.
[Coupled.Controls](CoupledControls.lean) checks its row lengths and ticks
in the kernel. The same file proves acceptance of a repeated positive
literal, rejection after adding its opposite, and both outcomes for the
[quantified controls](../Monadic/Controls.lean).
[Coupled.Controls.sizes](CoupledForecast.lean) checks the last column for
one and two clauses in the kernel without expanding any output terms.

Run from `lean/`.

```sh
lake build JCA.OffsetRun JCA.Offsets.Separation
python3 -B JCA/BitRun/check_ir.py
python3 -B JCA/OffsetRun/check_ir.py
lake env lean --stdin <<'EOF'
import JCA.OffsetRun
open JCA.OffsetRun
#eval Coupled.Controls.small
#eval Coupled.Controls.unfolded
#eval [0,1,2].map fun k =>
  (k, forecast k + 2, Short.forecast k + 2, Curve.forecast k + 2, Coupled.forecast k + 2)
#print axioms Coupled.three_sat
#print axioms Coupled.prefix_reduction
#print axioms Coupled.flat_prefix
#print axioms Coupled.optimal
#print axioms Curve.optimal
#print axioms Output.verified
EOF
```

## Meter and variants

[Layout](Layout.lean) proves that renumbering the visible wires preserves
answers. [Coupled.run](CoupledMeter.lean) normalizes the input, numbers
the gates and builds an indexed array. [Render](Render.lean) writes
each layer directly onto its final tail. [Grid](Grid.lean) charges every
unary constructor. Both long layers receive the same precomputed prime.

[Prime search](Bounds.md#finding-the-prime) takes quadratic work.
The [work model](../DAG/Meter.lean) charges primitive comparisons, scalar
arithmetic including remainders, array probes, list traversal, and bounded
constructor templates. [BitRun](../BitRun/README.md) accounts for the
prefix compiler and first-occurrence numbering, including suffix
comparisons. The bounds are for this operation model. Bit complexity,
generated instructions, stack use and allocation remain outside it.

In Lean 4.19 a strict call can evaluate a reference list supplied through
an implicit argument. Inlining `renderExtra` removes an extra construction
of the high equations. Inlining `LowerRun.Meter.array` removes a duplicate
array conversion. The [generated C check](check_ir.py) inspects selected
direct calls, counts grid passes, and follows workers in the grid loop.
It is a regression check, separate from the kernel proofs.

| Namespace | Label and row choice | Degrees from 3-SAT and prefixes |
| --- | --- | --- |
| [OffsetRun](SAT.lean) | Original quadratic Sidon marks on all M ports | 8, 40 |
| [OffsetRun.Short](ShortSAT.lean) | Modular differences with the same rows | 5, 25 |
| [OffsetRun.Curve](CurveSAT.lean) | Repeated [product gates](CurvePad.lean) force groups to share origins | 4, 20 |
| [OffsetRun.Coupled](CoupledSAT.lean) | One high tie per group, no padding | 4, 20 |

The padded compiler uses 2(n+1) physical groups, each with 4(n+1)+1
ports. The abstract independent family in `Curve.optimal` uses 3n+1
ports. Padding lets the compiler reuse the original wire type.

[Coupled.sat_lower and written_lower](CoupledLower.lean) bound actual
work from below by 12(62k+1)⁴ and size by (62k+1)⁴. The prefix compiler
uses the [full reachability table](Topology.lean). With q coordinates and
q input rows, even the table alone forces at least 296q⁵ clauses.
[Coupled.Families.large](CoupledControls.lean) exhibits ordinary inputs
of size at most 7q+2 with at least q²⁰ output cells and 12q²⁰ ticks.
The two families require x = x or x = g(x) at each coordinate.
The lower bounds here concern the coupled implementation.

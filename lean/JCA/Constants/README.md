# JCA over constants

[FSCD, Theorem `monadic`, part 3](../../../jca/paper/sections/monadic.tex)
concerns signatures without unary or branching symbols. The
[appendix](../../../jca/paper/sections/appendix.tex) gives a reduction
from graph 3-colourability. The Lean development includes the reduction,
a decision procedure and a separate polynomial certificate verifier.
All declarations below live under `JCA.Constants`.

## Run the examples

From the Lean project directory, run

```sh
lake build JCA.Constants
lake env lean --stdin <<'LEAN'
import JCA.Constants
open JCA.Constants JCA.Constants.Examples
#eval test link 1
#eval test link 3
#eval (accepted only letters (fun _ => False) [()] equal leftLight).length
#eval (maxima only letters (fun _ => False) [()] equal leftLight).length
#eval (greatest only letters (fun _ => False) [()] equal leftLight).isSome
#eval (greatest only letters (fun i => i = 0) [()] equal leftLight).map List.length
LEAN
lake env lean --stdin <<'LEAN'
import JCA.Constants
open JCA.Constants.Verifier JCA.Constants.Verifier.Examples
#eval (source.length, proofBits.length)
#eval execute only source proofBits
#eval execute only source missing
#eval execute only source []
#eval execute only (source ++ [false]) proofBits
#eval execute only source (List.replicate 100 false)
#eval (reduce only K (graphCodec.pack edge)).length
LEAN
```

[The first block](Examples.lean) solves the instance with one edge.
One colour gives `none`. Three colours give a two-equation answer.
[The next example](Controls.lean) asks for `x = y ⇒ x = a` over two
constants. Fixing either coordinate to `a` suffices. Fixing both gives
a third, more specific answer. The two maximal answers are incomparable,
so the search for a greatest answer returns `false`. Making the first
coordinate universal leaves a greatest answer of length one.

[The second block](WireControls.lean) has two rows, requiring `x = a`
and `x = b` respectively, both with trivial conclusions. Their witnesses
must differ. The 30-bit question and 6-bit certificate give
`(true, 15859)` under the [DAG meter](../DAG/README.md). Keeping the same
plan but dropping the extra input permission gives `(false, 15883)`.
A missing witness, trailing source bit and oversized witness give
`(false, 160)`, `(false, 152)` and `(false, 162)`. The one-edge graph
reduces to a 153-bit query.

## Reduction and answer structure

* [`Pair.three_colours`, `Pair.existential`](Reduction.lean) prove
  equivalence to `Graph.Colourable` for `HasAnswer` and all-existential
  `HasPrefixAnswer`. [`plain_iff`](Base.lean) covers even an empty family.
  The reduction needs just two distinct constants. Any other symbols
  may have arbitrary rank.
* [`Pair.D`, `Pair.C`](Rows.lean) put the palette before the vertices.
  One premise pins all vertices to `b`. Another pins all palette entries
  to `a` and requires the vertices to be `a`. Each edge gets its own
  premise pinning opposite endpoints to distinct constants. A vertex
  parameter must occur in the palette. Otherwise one could change it
  without changing the palette premise. [`Pair.recover`](Recover.lean)
  reads off a proper colouring from every accepted tuple.
  [`Pair.pattern_iff`](Palette.lean) also accounts for unused colours,
  aliases and repeated edges.
* For any number k of colours, [`Pair.prefix_reduction`](Reduction.lean)
  adds precisely the condition that every vertex is existential.
  [`Pair.cost_eq`](Size.lean) counts 4k + 7n + 7m + 2 units for a graph
  with n vertices and m indexed edges. A quantified name, implication,
  equation or term node costs one unit.
* [`Pair.maximal_iff`](MaximalColours.lean) identifies maximal answer
  relations with labelled proper colourings whenever the prefix allows
  them. Each such relation copies one palette coordinate to each vertex.
  A universal palette makes [every answer maximal](UniversalColours.lean).
  With at least two colours a nonempty graph cannot have a principal
  answer. [`Pair.required`, `Pair.tight`](Copies.lean) show that, over
  constants alone, solvable instances need exactly n equations at optimum.

## Decision, generalization and minimum size

[`solve`](Solve.lean) accepts a covering list of the symbols, a decidable
prefix, a covering list of the row indices and the two sides of every
implication. The correctness theorems assume the ground algebra is
inhabited. A singleton alphabet gives the empty conjunction.
`solve_iff` and `solve_plain` characterize success. `solve_sound` proves
validity, consistency and relevance, with no auxiliary variables and
at most one equation per existential position.

For two or more constants, [normalization](Canonical.lean) names a free
parameter by its first occurrence. Universal positions always introduce
themselves. Each existential position may introduce itself, reuse an
earlier root or name a constant. [`pool`](Enumerate.lean) rejects aliases
pointing to other aliases. [`pool_bound`](Count.lean) bounds the resulting
list by (n + q)^e for n coordinates, e existential positions and q listed
symbols. Each [row check](Search.lean) runs its own unification.
[`steps`](Steps.lean) bounds each run by the initial number of nonidentity
equations.

The following stronger results use `Alphabet rank` and the nullary rank
hypothesis. They compare relations after projecting away all auxiliaries.

* [`solutions`](Solutions.lean) proves that `accepted` covers every
  answer relation. A duplicate-free alphabet yields no duplicate
  relations. [`included_iff`](Solutions.lean) decides inclusion by
  substitution.
* [`maximal_relations`, `mem_above`, `above_exists`](Maxima.lean)
  characterize all maximal answers and those above a supplied tuple.
  Every solution has a maximal extension. [`greatest_iff`](Principal.lean)
  detects the existence of a principal answer and `greatest_sound`
  proves the returned equations present it.
* [`emit`](Emit.lean) needs one equation per non-root coordinate.
  [`emit_minimal`](Minimal.lean) proves a lower bound even for
  presentations with arbitrary auxiliary types. Every input is either
  bound by a unification pivot or accounted for by a residual root.
  A [strict generalization](Rank.lean) decreases this equation count.
  [`shortest_sound`](Shortest.lean) proves global optimality and
  maximality across all valid answers. The metric counts equations.

## Polynomial certificate verification

Names in this section are under `JCA.Constants.Verifier`. The fixed
signature has q symbols indexed by `Fin q`, all nullary. Semantic
equivalences use two distinct symbols. A query carries a quantifier mask,
a shared table and separate premise and goal lists for each row.

[`promotion`](Promote.lean) makes every canonical root an extra input.
The extra inputs let different implications choose different values of
the same free parameter. The graph verifier checks that every original
universal is still present. [`certificate`](Certificate.lean) uses at most
n plan gates for n coordinates. An empty row checks scope even when the
family has no implications. [`produce_sound`](Produce.lean) connects the
enumerator to the bitstream verifier.

* [`bit_certificate`, `quadratic`](Witness.lean) bound the certificate
  by 2n² + nq + 3n + 1 bits. [`raw_machine`](Encode.lean) starts from
  finite families of equations. [`encoded_plain` and
  `encoded_prefix`](Index.lean) allow arbitrary finite row covers.
* [`explicit_bounds`](Degree.lean) bounds the work for any witness by
  4310(q + L + 1)^9 ticks for L source bits. [`execute`](Machine.lean)
  meters both parsers, the length guard and graph checks, including
  rejection of malformed streams. The meter counts the primitive
  operations of the project’s DAG model.
* [`reduction`, `reduction_size`, `checked_reduction`](Three.lean)
  map arbitrary graph bitstrings to the checked language. A graph input
  encodes its vertex count and a length-prefixed list of endpoint pairs.
  Numbers use unary coding. For L input bits, the output has at most
  9(q + 3 + L + 1)² bits. Malformed graphs reduce to a malformed query.

The polynomial work bound concerns certificate **checking**. Exhaustive
search can take exponential time. The proofs establish equivalence and
output size for the graph compiler. They leave its running time, the
NP-hardness of graph 3-colourability and the translation from the DAG
meter to a machine model outside this development.

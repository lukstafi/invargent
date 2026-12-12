# Two occurrences per blank suffice for word equations

[Round 36](../../../jca/agent-collab/round-36-linear-examples.md)
considers an implication together with partial examples. When every
blank occurs at most once, the note gives a polynomial graph bound.
What happens if a blank can occur twice?

Over a monadic signature with a constant a and two distinct unary
symbols g and b, a single example now suffices to express arbitrary
word equations. The implication has **no prefix**. The [reduction](Reduction.lean)
accepts any source alphabet equipped with an injective numbering.
[Separation](Double.lean) rules out every polynomial bound on the
number of shared constructors in an answer, even with private names.

## What the example can say

The [input](Pattern.lean) consists of the fixed implication of
[PairWords](../PairWords/README.md) and one tuple P of patterns.
The implication must have an active witness, and every active witness
must satisfy its conclusion. The answer must also include an instance
of P. That instance can differ from the active witness.

Each entry of P is a ground term, a blank q, or g(g(q)).
[Shapes](Shapes.lean) checks these three alternatives.
[Partners](Partners.lean) computes two possible addresses for every
blank. A monadic term has a single leaf, so this bounds occurrences
across the entire tuple.

[System](System.lean) rewrites the equations as products with ground
pins. A letter gate becomes a product with a singleton word on the
left. Copy uses an empty word. A unit gate multiplies two empty words.
Each ground pin occupies a reserved position in the example.

For each product xy = z, link its three groups to the corresponding
word names. Each link uses two ordinary occurrences of one blank.
Then use two more blanks.

* Put g(g(q)) at the right output and the first marker of the left
  group. The marker receives the entire right value.
* Put r at the left and result outputs. Their agreement forces the
  left group to use that marker. Its ending must agree with the result,
  so the right output also has the designated ending.

The [product argument](../PairWords/Trace.lean) thus avoids a third
occurrence of q. [Recover](Recover.lean) extracts a word solution from
any completed example. [Fill](Fill.lean) and [Complete](Complete.lean)
assign a single tree to each blank in the converse direction.

## Sizes

[Size](Size.lean) counts the implication and the whole tuple as written
trees. Each tuple position also costs two units for its coordinate and
equality sign. For source size L in Direct.cells and letter numbers
at most d the bound is 4,831,202 (L+d+1)⁵. This is a written-size
bound. The [metered two-row compiler](../PairRun/Measured.lean)
uses the extra twin test and a different representation of the example.

[Forced](Forced.lean) extracts a word assignment with the literal codes
intact. Each base group i fixes a public value at every instance of
the answer. That value is its word applied to the low ending of length
i+2. The [depth bound](../Certificate/Necessary.lean) charges each
letter and the leaf to a written constructor.

[Double](Double.lean) pins the initial word to a single coded letter
of length three and doubles it n times. The last group alone forces
3·2ⁿ+n+3 constructor nodes. The written input size plus one is at most
29,499 (n+1)⁵. There is no resulting lower bound on the size of a
certificate in a representation other than answer equations.

## Replay

From the repository root run

```sh
cd lean
lake build JCA.Twice
lake env lean --stdin <<'LEAN'
import JCA.Twice
open JCA.Twice
#eval [0,1,2,3].map Controls.counts
#print axioms reduction
#print axioms paired
#print axioms Double.separation
LEAN
```

The triples count coordinates, written size and forced constructors.
For n = 2 they are (1738, 74437, 17).
[Controls](Controls.lean) also checks the repeated and transposed
two-letter examples.

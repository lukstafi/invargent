# One implication and one complete ground example

[PurePin.Blocks.reduction](Reduction.lean) reduces 3-Partition to a single
implication **without a prefix**. The premise and conclusion use only
variable equalities, on disjoint sets of variables. All the constructors
occur in one ground example. A constant and a unary constructor suffice.
The proof also works when answers can use arbitrary branching constructors.

The question is [LinearExamples.Plain](../LinearExamples/Question.lean).
The answer presents a relation by equations and projects away auxiliary
variables. Some tuple in the relation must satisfy the premise D. Every
tuple in the relation satisfying D must satisfy the conclusion C. The
relation must also contain the given example. The example can fail D.

The [FSCD corollary on a second premise](../../../jca/paper/sections/two.tex) (`cor:example`)
explains how a required partial example can give undecidability.
[Round 35](../../../jca/agent-collab/round-35-required-example.md#L35)
gives a certificate for a complete ground example and a hardness proof
with a prefix. [Round 36](../../../jca/agent-collab/round-36-linear-examples.md#L34)
drops the prefix by using [several examples](../BitPins/README.md) with
independent blanks. Both reductions below drop the prefix and use just
one complete example. They need a constructor of positive arity.
[LinearExamples](../LinearExamples/README.md) treats certificates for
the larger class with independent blanks.

## A placement test for arbitrary variable equalities

Fix a [spine](../GroundPin/Spine.lean) by choosing a constant a and a
constructor g of arity r > 0. Write G(t) for g with t in one fixed
argument and a in all other arguments. In the example, coordinate x is
a spine of height h(x), formed by applying G to a exactly h(x) times.

For any finite list covering the coordinates, [criterion](Criterion.lean)
equates [answer existence](Edges.lean) with the following placement.

1. Choose one natural number s per connected component of D ∪ C on the
   **coordinates**. Translate each coordinate to the label h(x) + s(x).
2. Draw the undirected D edges on the **labels**. Equal labels coincide.
   The endpoints of every translated C edge must now be connected.

For example, let D equate the first two coordinates and C the last two.
The first row below shifts the D edge from 0–1 to 1–2. Its answer tuple is
`(P₁, G(P₂), G(P₁), G²(P₂))`. Setting both parameters to a gives the
example. Setting P₁ to G(a) and P₂ to a activates D. Whenever P₁ equals
G(P₂), the last two coordinates agree.

| Example heights | Shifts returned by the solver | Reason |
|---|---|---|
| 0, 1, 1, 2 | 1, 1, 0, 0 | Equal gaps |
| 0, 1, 3, 2 | 2, 2, 0, 0 | Reversed edge |
| 0, 0, 0, 0 | 0, 0, 0, 0 | Conclusion endpoints coincide |
| 0, 1, 0, 2 | none | Gap two cannot fit gap one |

[Controls.gap](Controls.lean) proves the exact test for all four heights.
Either the conclusion gap is zero or the two absolute gaps agree.
`reject_distortion` shows how shifting the two ends of one edge separately
would accept the last row.

### Why translations suffice

* **From a placement to an answer.** [Translate](Translate.lean) puts
  parameter Pₖ under h(x) copies of G at coordinate x, where k is its
  translated label. All parameters set to a reproduce the example.
  Choose N at least every label. Setting Pₖ to the spine of height N − k
  gives height N − s(x) at x, so D holds. For any parameter assignment,
  pad each coordinate by s(x) copies of G. The result depends only on k.
  Padding preserves and reflects equality along D and C. Connectivity
  therefore gives [relevance](Criterion.lean).
* **From an answer to a placement.** [Edges](Edges.lean) recovers a tuple
  pattern for the projected relation. Take one valuation realizing the example
  and one realizing an active tuple v. Let ℓ(x) count consecutive g nodes
  along the distinguished path of v(x). It agrees across D and C.
  [Necessary](Necessary.lean) proves that every Boolean coloring of the
  signed labels h − ℓ respecting D respects C. If a C edge crossed two
  D components, coloring one component true and all others false would
  contradict this. Adding a common M at least every ℓ(x) gives the
  shifts s(x) = M − ℓ(x).
* **Why the coloring works for branching terms.** Flip the colors if
  needed to color zero false. [Bump](Bump.lean) traverses the active
  tree starting at height h(x). At each g it decrements the height on
  the distinguished child and restarts at zero on each side child. At
  any other root it writes a spine of height zero or one according to
  the color there. The new distinguished length is ℓ(x) plus the bit
  at h(x) − ℓ(x). [Lift](Lift.lean) proves this transformation comes
  from one simultaneous reassignment of the shared parameters. A coloring
  respecting D preserves the premise, so relevance forces equal new
  lengths across C. Since the original lengths already agree there,
  the colors agree too.

The [transfer theorem](Criterion.lean) follows because placement is
independent of the chosen signature. [Interval](Interval.lean) keeps
just the integer positions in the union of the intervals
`[s(x), s(x) + h(x))`. Counting these positions below each endpoint
preserves every interval length. Hence [normalize](Finite.lean) bounds
all translated labels by the sum of the example heights. The theorem
`canonical` gives an answer using just one parameter per distinct label.
[Verify](Verify.lean) checks shifts and computes connected components.
[Solve](Solve.lean) searches shifts up to that sum, one per component.
`solve_iff` proves correctness and completeness. `emit_sound` verifies
the resulting equations. The search can be exponential.

## Two reductions from 3-Partition

Use the [source promise](../Partition/README.md) from
[Round 30](../../../jca/agent-collab/round-30-monadic.md#L12) and the
[FSCD proposition](../../../jca/paper/sections/one.tex) (`prop:partition`). There are
3m positive weights of sum mB, each strictly between B/4 and B/2.
Thus load B forces exactly three items. Indices start at zero.

### PurePin uses only variables in the implication

[Blocks](Blocks.lean) places bin j at start Sⱼ = (m + 1 + j)(2B + 1).
The [instance](Instance.lean) has the following example heights.

* C is one star with hub at 0 and leaves at all B + 1 positions
  Sⱼ through Sⱼ + B of every bin.
* D has one bridge per bin from 0 to Sⱼ. Each item of weight w also
  supplies a star with center 0 and tips 1 through w. Every star and
  bridge uses fresh coordinates.

Given a partition, leave the bridges and C fixed. [Position](Position.lean)
slides each item star to the end of the preceding item in its bin,
starting at Sⱼ. This connects every position back to the hub.

Conversely, D has exactly m(B + 1) edges to connect the hub to that many
distinct leaves. [Count](Count.lean) contracts an edge to prove this is
the minimum. [Exact](Exact.lean) rules out any other endpoint, since
contracting it would leave too few edges. [Decode](Decode.lean) forces
each long bridge to start at the hub, since its length exceeds the
distance between any two leaves. Each item edge is shorter than the gap
between bins and too short to reach the hub. Thus each item star lies
entirely in one bin.

[Local](Local.lean) extends a coloring of that bin by giving everything
outside it the color of its start. Hence the assigned stars
alone must [connect](Load.lean) its B remaining positions to the start.
The count gives load at least B in every bin. The total forces equality.

### GroundPin uses ground terms in the implication

[GroundPin.reduction](../GroundPin/Converse.lean) gives a second way
to force the loads. Put L = 2mB. Slot k in bin j has
[mark](../GroundPin/Labels.lean) M = 2Bj + k + 1, with k < B.

| Coordinate | Example height | [Implication](../GroundPin/Problem.lean) |
|---|---:|---|
| Slot marker | M | C sets it to a |
| Slot anchor | 0 | D sets it to the spine of height L + 1 − M |
| Item start | 0 | D equates it with each unit of this item |
| Unit t of the item | L + t + 1 | Same equality |

[Allocate](../GroundPin/Allocate.lean) gives each item consecutive slots.
[Forward](../GroundPin/Forward.lean) copies the first anchor into the item
start. It pads each assigned marker by that anchor’s target height to
form a unit. Equality with the start forces the marker to equal a.

Conversely, every marker changes root between the active tuple and the
example, so it is a bare parameter. Anchors and starts evaluate to a in
the example, excluding this parameter. If no unit read it, changing it
alone would preserve D and violate C. [Cover](../GroundPin/Cover.lean)
therefore finds a unit for every marker. By [shift](../GroundPin/Read.lean)
its item start has active distinguished length d satisfying
d + M = L + t + 1. Distinct marks require distinct units. The gaps between
bins prevent one item from supplying marks to two bins.
[Converse](../GroundPin/Converse.lean) recovers load B by counting.

### Written size

Let z = mB + 3m. Count coordinates, equations, one example header and
every term node. A spine of height k costs [1 + kr nodes](../GroundPin/Sizes.lean).
The bounds use unary source weights.

| Construction | Coordinates | D equations | C equations | Written size at most |
|---|---:|---:|---:|---:|
| [PurePin](Size.lean) | 2z + 1 | m(B + 1) | m(B + 1) | (15 + 64r)(z + 1)² |
| [GroundPin](../GroundPin/Reduction.lean) | 3mB + 3m | 2mB | mB | (18 + 6r)(z + 1)² |

[PureRun](../PureRun/README.md) separately meters the generation of
numbered PurePin instances. Strong NP-hardness of 3-Partition is external.

## Replay

Run from the Lean project directory.

```sh
lake build JCA.GroundPin JCA.PurePin
lake env lean --stdin <<'LEAN'
import JCA.PurePin
open JCA.PurePin.Controls
#eval run (heights 0 1 1 2)
#eval run (heights 0 1 3 2)
#eval run (heights 0 0 0 0)
#eval run (heights 0 1 0 2)
#eval names (heights 0 1 1 2)
#eval Chain.run
#check verified
#check rejected
#check examples
LEAN
```

[Controls](Controls.lean) verifies the emitted answer, checks parameter
sharing for a binary constructor and rejects the unequal gaps. In
`Chain.two_steps` two unit edges span a gap of two. Deleting either edge
makes the search fail. Finally, `examples` applies both reductions to the
[capacity 15 instances](../Partition/Controls.lean). Two copies of 4, 5, 6
split into triples. Three copies each of 4 and 6 cannot make an odd sum.

# Two compatible input-only implications

[The FSCD appendix](../../../jca/paper/sections/appendix.tex#L674) sketches a
reduction from a torus of side 2ⁿ. The input gives the low bits first.
An array for the whole board has depth 2n. The compiler writes equations
about that array without spelling out its leaves.

From `lean/` run

```sh
lake build JCA.Tiling
lake env lean JCA/Tiling/Smoke.lean
```

The second command exercises the executable compiler at widths 0, 1 and
2. [Smoke.lean](Smoke.lean) gives a small example of defining decidable
adjacency and passing a list covering the tiles.

## Main results

All names below are in `JCA.Tiling`. [Compiler.lean](Compiler.lean)
gives the executable reduction `Torus.run`. For a domino instance `D`,
width `n` and tile cover `tiles`, `Torus.run_iff` proves

```lean
let J := Torus.run n D tiles
HasPrefixAnswer J.U J.D J.C ↔ ∃ G, D.Tiled n G
```

The left side quantifies over arbitrary additional variables and finite
conjunctions of equations, using [the shared definition](../Presentation.lean).
The right side checks horizontal and vertical neighbours with wraparound
and pins the prescribed word on row zero. Lists of length n represent
coordinates. The grid function can take arbitrary values off that domain.
The equivalence includes the one-cell torus.

`Torus.run_eq` identifies the executable compiler with `Torus.compile`,
the version for which Lean can use classical decisions. Thus the following
results apply to both.

* `Torus.sizes` bounds the number of variables and the lengths of both
  rows by explicit polynomials in n, the word length and the tile count.
  [Enumeration.lean](Enumeration.lean) constructs the finite lists.
  [Shallow.lean](Shallow.lean) proves every side is a variable or a pair
  of variables. Premises mention only the initial universal block.
* `Torus.compatible` supplies a single assignment satisfying both premises.
  [Public.lean](Public.lean) goes further. `Torus.supplied` proves the
  equivalence when a specified complete tuple must be an instance of
  the answer. By `Torus.height_le` each coordinate points into the same
  chain of 3n+1 ground trees. The first is the constant. Each next one
  pairs the preceding tree with itself.
* [Promise.lean](Promise.lean) proves `Torus.promise`. If the word fits
  and each direction has at least one legal pair, every ground input
  admits outputs satisfying both implications. At a joint input all
  permitted colors of a given array coincide with both of its probes.
  At an input satisfying only the second premise we can fill the boards
  freely except for the pins. [Examples.lean](Examples.lean) gives both
  a positive family and a family with this promise and no answer.
* [Signatures.lean](Signatures.lean) transfers the equivalence, depth
  bound and compatibility to any signature with a constant and a symbol
  of arity at least two. To recover a binary answer we lift a parameter
  assignment, use relevance, then discard the padding. The lifted values
  agree on the inputs because the pattern is fresh there.
  [PaddedPromise.lean](PaddedPromise.lean) proves `Torus.branching_promise`
  for arbitrary inputs, including trees with unfamiliar constructors.
  It decomposes genuine padded pairs and treats every other compound
  tree as an independent leaf.

## Where the two observations do the work

[Ports.lean](Ports.lean) defines the table of [round 46](../../../jca/agent-collab/round-46-two-observations.md).
Each transfer e has private left colors. Each array k has two shape
tests j. Register 0 is the marker for that test.

| Universal name | First observation | Second observation |
| --- | --- | --- |
| Copy port for e and letter a | Private color (e,a) | Source color for a |
| Map port for e and letter a | Private color (e,a) | Destination image of a |
| Test port of a right array | Marker (k,j) | Permitted right color |
| Test port of a private left array | Permitted private color | Marker (k,j) |
| Raw color | Itself | Itself |
| Register at level d | d doublings if testing here, otherwise itself | Same rule for this side |

`Net.classify` checks every constructor of the input type. This discharges
the port hypothesis of [twins](../../../jca/agent-collab/round-46-probes.lean#L66).
When a register replaces a whole subtree in one test, the opposite
observation leaves its private name in the stored array. The other test
cannot produce that name. Equality of the two stored observations
therefore forces ordinary leaves at exactly the declared depth.

[Maps.lean](Maps.lean) proves `Net.port_forced` and `Net.genuine`.
The private color selects one occurrence and one source letter. The
required right alphabet distinguishes the copy from the map, even
when the image is a pair. [Rows.lean](Rows.lean) checks relevance by
evaluating the two generic observations. The written equations double
each preceding register once. [Reduction.lean](Reduction.lean) recovers
all stored arrays and constructs terms in the other direction.

[Torus.lean](Torus.lean) and [Equivalence.lean](Equivalence.lean)
implement the [round 45 array argument](../../../jca/agent-collab/round-45-tiling.md).
The three equations for a rotation send the last address bit to the
front. After n rotations the row bits come first. The n+1 carry classes
cover every increment, including overflow. Each requested address prefix
gets a separate chain of cuts and sibling names. The implementation also
reserves four target arrays per level for compact initial rows. The
ordinary word problem leaves their contents free.

## A lower bound on sharing

[Diagonal.exponential](Diagonal/Lower.lean) gives a positive family
with width n+1. Every fresh answer pattern has at least 2ⁿ⁺¹ distinct
subterms in the first checker of board zero. This includes patterns
with extra parameters. The theorem measures a DAG by a list covering
the subterm at every path. Each shared node may appear just once.

[Positive.lean](Diagonal/Positive.lean) supplies a tiling and polynomial
size bounds. [Blocks.lean](Diagonal/Blocks.lean) pins the first row by
shallow equations for blank blocks with one exceptional tile. Each next
row shifts the current bit one position, so each column has its unique
one at a different height. [Subterms.lean](Diagonal/Subterms.lean)
shows why these distinct subtrees already occur in the answer pattern.
The shape test restricts each generator to an atomic storage image,
so substitution cannot introduce a subtree that distinguishes two columns.

## Scope

These proofs establish the reduction, output bounds, promises and
subterm lower bound. The NEXP-hardness of the source problem, a running
time bound for the compiler and membership in NEXP are outside these
files. The executable smoke tests check actual equation counts on three
small inputs. The universal equivalence and size results are Lean proofs.

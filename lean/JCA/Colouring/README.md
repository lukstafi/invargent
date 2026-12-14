# Graph colouring with one implication

Run `lake build JCA.Colouring` in `lean/`. The declarations below live in
`JCA.Colouring`. [The FSCD proposition](../../../jca/paper/sections/one.tex) (`prop:colouring`)
and [its appendix proof](../../../jca/paper/sections/appendix.tex) (`app:lower`) give
the first two constructions. The last two reduce the number of inputs
available to the outputs from six to three and then to two.

In every row, `reduction` says that the constructed instance has an answer
iff the given graph has a proper three-colouring. Graphs have `n` vertices and
`m` indexed edges. Loops and repeated edges are allowed. The target needs
a constant `a` and a constructor `f` of arity `d ≥ 2`. We write binary terms
with the remaining arguments filled by `a`. An answer may use the entire
signature.

| Theorem | Prefix | Premise | Conclusion |
|---|---|---|---|
| [Pins.reduction](PinsForward.lean) | ∀ᵐ ∃ⁿ⁺² | one output equality | m + 1 equations |
| [PinsData.reduction](PinsData.lean) | ∃ⁿ ∀ᵐ ∃² | one output equality | m + 1 equations |
| [Six.reduction false](SixForward.lean) | ∀⁶ ∃ⁿ⁺¹ ∀ | six input equations | one equality |
| [Six.reduction true](SixForward.lean) | ∃ⁿ ∀⁶ ∃ ∀ | same | same |
| [Three.reduction](ThreeProof.lean) | ∀³ ∃ᵏ⁺¹ ∀ | three input equations | one equality |
| [Two.reduction](TwoProof.lean) | ∀² ∃ᵏ⁺²ᴸ ∀ | one input equality | one equality |

Here `k = 3n + 3m` and `L = n + 3m`. Each premise is fixed up to an
injection of names into the prefix. See [Names](Names.lean), [Three](Three.lean)
and [Two](Two.lean). [Base](Base.lean) defines `One` as `HasPrefixAnswer`
on a singleton family. This quantifies over finite equation presentations
with fresh names. The proof of `one_iff` uses [term_strategy](../Strategy.lean)
to pass to scoped output terms. In this form the premise needs a witness
and every assignment satisfying it must satisfy the conclusion.

## The two proofs from the paper

* **Pins.** At a witness, the two terms in the premise evaluate to the
  same ground list of tagged colour pairs. Every edge input must occur in
  one of these terms. Otherwise we could change that input to `a`, preserve
  the premise and break its conclusion equation. Its value therefore occurs
  in the list. [Palette](Palette.lean) proves that every subterm of the
  required shape encodes two distinct colours. Conversely a colouring tells
  us where to substitute each input into its copy of the palette.
* **Six.** For a free last input `r`, the six visible inputs have the form
  `f(label,r)`, one per pair of distinct colours. [Readers](Readers.lean)
  proves `Kit.rigid` for arbitrary labels. A scoped term producing a list of
  such pairs uniformly in `r` chooses a whole input at each position.
  It cannot manufacture `r` by itself. This forces a legal colour pair for
  every edge even when the vertex terms can read the six inputs.

[Controls](Controls.lean) checks the triangle and the four-clique. Two
changes accept **every graph**, including the four-clique. [Untagged](Untagged.lean)
removes the tag, exposing a pair of equal colours inside a colour term.
[Earlier](Earlier.lean) puts the last input before the list output, letting
the latter build all the required list elements directly.
[PinsData](PinsData.lean) formalizes Round 27's three-block initial-data prefix
`∃ⁿ ∀ᵐ ∃²` (`PinsData.reduction`, `prefix_equivalence`, `size_exact`) and checks
both `Pins` and `PinsData` against `Decision.Active.ThreeBlock` and
`InputOnly (Active.Source U)`. [PinsControls](PinsControls.lean) adds loop,
repeated-edge, edgeless, minimal misplaced-pin (`y = a`), identical-body,
single-copy palette (`repEdge` verdict flip), and edge-in-premise controls over
arbitrary `Kit` signatures. See the [Round 27 colouring companion note](../../../jca/agent-collab/round-27-colouring.md)
for the executable Python comparison against an independent 3-colouring oracle.

## Two visible inputs suffice

[Triples](Triples.lean) gives each vertex three bits and requires exactly one
true bit. For each edge and each colour, take the two corresponding vertex
bits and a fresh slack bit. Exactly one must be true. The slack bit exists
precisely when the endpoints do not both use this colour. These are the
`L` tests on `k` bits. [Three](Three.lean) reuses the six-input proof with
three labels for the possible positions of the true bit.

[Two](Two.lean) encodes a bit as `0 = a` or `1 = f(a,a)`. At the hidden
input `r`, a token for bit `b` is `f(r,b)`. Lists use `f` for cons and
`a` for nil. The premise fixes one visible input to a single zero token
and the other to the list `1101000`. For a test on bit outputs `x,y,z`,
the conclusion asks a new output to equal the seven tokens
`x x y 1 z y z` followed by a new tail output. All tests are packed into
one equality.

[Blocks](Blocks.lean) proves that a scoped term supplying this list must
copy the whole block or build a zero token and continue. The proof varies
`r` to exclude a projection and reads off the bits at `r = a`. [Alignment](Alignment.lean)
shows why the fourth token is marked. At most three zeros can precede the
block. One zero contradicts the repeated `x`. Starting the block after
zero, two or three zeros selects `x`, `y` or `z`, respectively. Conversely
put that many zeros before the block and use the same number for the tail.

## Size and scope

[Size](Size.lean) defines `total` to count prefix positions, equations and
every occurrence of a variable or constructor on either side, including
padding and repeated subtrees. Each namespace proves `size_exact`.

| Family | Size |
|---|---|
| Pins | n + 8 + m(4 + 47d) |
| Six | n + 29 + 24d + 3dm |
| [Three](ThreeSize.lean) | k + 11 + 18d + 4dL |
| [Two](TwoSize.lean) | 5n + 9m + 9 + 20d + 17dL |

The sizes are linear in the graph for a fixed signature. The Lean theorems
prove the equivalences and these counts. They leave the NP-hardness of
graph three-colouring, bit encodings and running-time analysis external.

## What changes with one visible input?

[Single.solve_iff](Single.lean) gives an executable test for one implication
with an input-only premise when every output sees at most the same one
input. This covers ∃* ∀ ∃* ∀* on every signature with an `Alphabet` and
decidable equality of symbols. [Single.sound](Single.lean) verifies that
the returned terms form a scoped strategy with a witness and relevance.

1. Unify the premise. The visible input now denotes a term `G` in the
   residual names. Keep those names rigid in the conclusion. Each output
   value must be generated from `G` using constructors. Earlier data must
   also be ground. [SingleStrategy](SingleStrategy.lean) derives these
   obligations from the equation-answer semantics.
2. Unify the conclusion, then [restore](SingleSolve.lean) rigid names
   that the ordinary unifier aliases to flexible variables. This gives a
   template for each output. Its flexible variables must themselves take
   generated values.
3. [SingleCuts](SingleCuts.lean) determines where the template must
   copy `G`. Count the longest path ending at an explicit rigid name,
   including that leaf. Ignore flexible variables. If a constructor
   template has positive count at most that of `G`, it must match `G`
   whole. Otherwise a child containing a rigid name would have to generate
   a value at smaller count than `G`. The key [depth lemma](SingleDepth.lean)
   says that an inserted generated term strictly inside a copy of `G`
   must be ground.
4. [Match](SingleMatch.lean) each cut against `G`. For each flexible
   variable choose the first proposed subtree or use the ground default.
   Whenever a solution exists, all proposals agree and this replacement
   preserves both generation and [ground data](SingleData.lean).
   [Decode](SingleDecode.lean) the resulting terms and check the original
   conclusion by syntactic identity after premise unification.

The solver uses two calls to the [ordinary tree unifier](../Decision/Solve.lean)
and tests one candidate. Lean proves completeness without a search over
strategies. It supplies no running-time bound for the tree implementation.
[SingleExamples](SingleExamples.lean) computes acceptance when a cut forces
a nondefault datum. It checks rejection for a conflicting datum, an
inaccessible projection and a datum that would need to see the input.

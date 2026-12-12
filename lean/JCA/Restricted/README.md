# Which constructor restrictions decide live typability?

The question comes from the end of [the source section](../../../jca/paper/sections/source.tex).
The answer for **no sharing across indices** depends on whether we require
the declarations to be the literal output of the two MGUs in the paper.

* In the MGU image, no sharing gives a decision procedure at **every
  depth**. Every residual variable already has a bare position. A second
  occurrence would have to be in another index.
* For general declarations of the same two-case form, even **no sharing
  and index height at most three together** admit a reduction from
  simultaneous rigid E-unification with ground hypotheses. T can be
  unary. Three symbols in the index language can have large arities.
* With a **fixed alphabet of arity at most two** inside the index terms,
  there are separate transfers for bounded height and for no sharing.
  The bounded-height construction grows the arities of T and the fields.
  The no-sharing construction keeps all arities fixed for a fixed source
  system with a varying ground input.

The lower bounds here are Lean reductions from
[finite rigid systems](../Chains/README.md). Applying the undecidability
and fixed-system representation theorems cited in
[the paper](../../../jca/paper/sections/two.tex) gives the corresponding
negative answers. This directory does not formalize those external
theorems. It leaves open the combination of fixed bounded-rank index
alphabet, a height bound, and no sharing. It gives no lower bound for
index height two.

## The exact fragment

As in [Programs](../Programs/README.md), the expression is
`function K₁ w → U₁ w | K₂ w → U₂ w`. The declarations are

```
Kᵢ ∶ ∀ β. Eᵢ(β) → T(Kᵢ(β))
Uᵢ ∶ ∀ γ. Eᵢ(Uᵢ(γ)) → R
```

Here K and U on the right denote tuples of first-order terms. Their
parameters may repeat or go unused. All trees are finite.
[Bounded](Depth.lean) measures each of those terms separately, counting
a variable or constant as height one. [NoCross](Separate.lean) tests
whether a variable occurs in two **different** positions of the K
tuple or in two different positions of the U tuple. Repetition inside
one term is allowed. A field parameter may of course occur in both
Eᵢ(β) and the result of Kᵢ. [Profile](Profile.lean) supplies verified
Boolean tests `bounded` and `noCross` for these conditions.

A single scheme must type every substitution in the declared signature,
including the datatype constructors and arrow. Both arms must open,
possibly at different substitutions. This is type reachability.
[Accept](Semantics.lean) tests the domain tuple Q. For each arm Q and Kᵢ
must have a common instance, and **every** way of opening Kᵢ at a Q
instance must give a field tuple covered by Uᵢ. An accepted Q gives
the full scheme T(Q) → R. A different result pattern may be possible
at instances opening neither arm.

[Equivalence.correspondence and Equivalence.raw](Exact.lean) prove that
the InvarGenT core judgments and the four prefixed implications agree
on the whole argument/result pair relation and on existence, for
**arbitrary** K and U. This generalizes the correspondence for translated
MGUs. Unify Q with Kᵢ and match Uᵢ against the MGU's field tuple.
The [computed substitution](Skolem.lean) for γ can read parameters of Q
and the current β. At any actual opening the MGU fixes that valuation,
so the same substitution works there. [Plan.install](Play.lean) writes
the scoped equations. In the other direction, validity permits replaying
each universal opening while keeping both function types fixed.

## Running the decision procedures

From `lean/`, use `lake build JCA.Restricted`. Import
`JCA.Restricted` and open `JCA.Restricted`.

| Entry point | Result |
| --- | --- |
| [check P Q](Search.lean) | Decides acceptance of a written Q for any program. |
| [synthesize P Q](Skolem.lean) | Computes both consumer instantiations as terms. Correct for accepted Q. |
| [solve P syms](Solve.lean) | Returns `.yes Q`, `.no`, or `.outside` for a program with a roster of its old symbols. |
| [greatest P (good P i)](Greatest.lean) | In the pinned class, searches for a principal live scheme. |

[solve_outside, solve_core, solve_prefix and solution](Solve.lean)
characterize the domain exactly and verify both answers on it.
The solver needs decidable equality on the finite alphabets and tuples.
It uses exhaustive search. A finite search bound does not imply that
the enumerator will scale to a compiler workload.

### One pinned arm

[Pinned](Pinned.lean) means that the composite Kᵢ(Uᵢ) is ground for one
arm. The other arm may use arbitrary terms. Every accepted scheme
generalizes this one ground tuple, so its finite prunings with all
possible parameter identifications exhaust the domain relations.
[The result is forced to R](Ground.lean) even at nonmatching instances.
[principal_iff](Greatest.lean) tests for a greatest scheme by pairwise
coverage among the surviving candidates.

### Linear tuples at arbitrary depth

[Independent](Linear.lean) means that each variable occurs at most
once in its entire tuple, separately for each K and U. In particular
it excludes repeated occurrences within one index.
[noCross_independent](Profile.lean) proves equivalence of the two
conditions when the variables have residual positions.
[image_iff](Image.lean) applies this test to the paper's MGU image.
[Shallow.Spec.not_residual](Image.lean) explains why the shallow lower
bound cannot be a literal output of that translation.

With linear tuples, constructor positions suffice to recognize their
instances. Overlay the shapes of the two composites. At a clash of
symbols the candidate must have stopped at a parameter. Below positions
unobserved by both, [trim](Overlay.lean) replaces subtrees by one fresh
parameter. It preserves all observable tests for both arms. A field
variable absent from Kᵢ can vary freely at a live instance, so Uᵢ must
accept any value there. [shorten](Synthesis.lean) and [small](Bound.lean)
give a witness whose total index size is at most the total number of
term nodes written in the four declarations.

### Flat linear K with arbitrary U

[Flat.Tests](Flat.lean) allows Kᵢ to copy any field once or ignore it
and to test any index against a constant. Uᵢ may contain arbitrary
nested terms and sharing. Cap parameters of the two witnesses at
constants. Forget the names of all constants and [unify the resulting
shapes](Outline.lean), including a constraint for each hidden field.
Cut unobserved subtrees at holes in the common shape.
[The cut commutes with evaluation](Slice.lean), preserving repeated
γ occurrences. [Reflection](Align.lean) lifts each new K opening to
an old one. [Decorate](Decorate.lean) enumerates constant choices and
[Flat.solve](FlatSolver.lean) rechecks the original constraints.

[Controls](Controls.lean) and [Diagonal](Diagonal.lean) include executable
accept, reject and outside cases. [Smoke](Smoke.lean) checks that a
consumer really constructs f(x,x) from a scheme parameter. It also
proves that a concrete family in each lower bound accepts exactly the
one input leaf true.

[Probe](Probe.lean) compiles a smaller pair of inputs with unrestricted
premises. Both conclusions demand x = a in one input. The other switches
the second demand to x = f(a,a). The executable checks confirm that both
outputs have height exactly three and no sharing across indices. Both
fall outside the solver. The unrestricted checker accepts the written
candidate for the first and rejects its counterpart for the second.
The proof of `Probe.raw` rules out **every** candidate in the second case.

## How the shallow reduction works

[Shallow.reduction](Tiny.lean) has both the core and raw-prefix
equivalences. [Spec.transfer](Tiny.lean) isolates the gadget from SREU.
Start with old indices kᵢ over Y that include a copy of each variable,
and a single equation per arm, written over Y after substitution.
For the SREU application these come from the old binary K tuple and
the single packed conclusion.

1. [Name every subterm](Gates.lean) on either side and in either arm.
   A gate reads a variable or applies one old constructor to the names
   of its children. Write u for the tuple of old variables and gate
   values. Its entries are separate field parameters.
2. [Pack](Shallow.lean) the shallow old indices, gate values and two
   extra positions into one Box argument to T. In arm i, position i is
   the field variable t. The opposite position contains a marker Mᵢ
   whose children list u, then the gate values again, then the two
   sides of the equation. The two arms use different marker roots.
3. Only Uᵢ's argument for t imposes a test. Its pattern is Mᵢ with a
   **fresh** tuple for u, the one-step gate expressions on that tuple,
   and the same fresh variable twice for the equation. A marker passes
   this test exactly when every gate has its intended value and the
   [equation holds](Readout.lean). All other U arguments are distinct
   bare parameters disjoint from this test.
4. [Intersect](OpenBox.lean) an arbitrary candidate with the Box shape.
   [Both extra positions must be bare parameters](Switch.lean), since
   the two openings require different roots. Each position is filled
   by a marker in the opposite arm. It cannot occur in another column.
   Every variable used there occurs strictly under that marker, and any
   old constructor above those variables has a different root.
   If the parameters were different we could change only t to R and
   falsify the test. Thus they are the same parameter.
5. Every opening now passes the marker test. Take one witness per arm
   and [anti-unify](Recover.lean) their old columns. Both witnesses
   compute every gate by the same expression on the copied variables.
   Anti-unification preserves those expressions. Any match of the old
   columns therefore reconstructs all gate values. Fill both extra
   positions with the current marker and apply relevance. Conversely,
   [expand](Enlarge.lean) any old answer by the gate expressions and
   one new parameter shared between the two extra positions.

[Width](Width.lean) measures the tradeoff. For m old positions, n old
variables and N written nodes in the input tuples and equations,
including repetitions in the covers, Box has arity m + N + 2 and each
marker has arity n + 2N + 2. These are sizes of the intermediate input
to the gadget. No polynomial running time for the whole reduction is
asserted.

## Other transfers

* [Separate.reduction](Disjoint.lean) uses one binary tag per arm.
  A single extra marker contains all old columns and both sides of the
  conclusion. [Replay](Tie.lean) forces the test to use the marker's
  parameter. [FixedSize](FixedSize.lean) keeps every arity and both U
  declarations fixed as the ground input varies.
* [Tagged.bounded](Narrow.lean) and [Tagged.raw](Raw.lean) fix the old
  signature a/0, f/2, g₀/2, g₁/2. They use one gate per subtree of the
  input code, one value and one test per gate, and additional slots.
  [Replay](Force.lean) forces each test to use a diagonal slot. Several
  slots may share a name. The height bound depends on the fixed system
  and variable, never on the input.
* [Wide.bounded](Depth.lean) keeps T and the field arities fixed. A
  single symbol has arity twice the input code's node count. A spare
  data coordinate can be [replayed unchanged](Recheck.lean) in both
  rows, which enforces the same input labeling.
* [Packed.reduction](Reduction.lean) makes T and both Eᵢ unary over
  just a/0 and f/2. This variant uses a structured field Eᵢ(pack β)
  in Kᵢ. It has its own core typing proof and lies outside the literal
  `Program` form above.

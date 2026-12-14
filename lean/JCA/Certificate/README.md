# A polynomial shared graph for one implication

Run `lake build JCA.Certificate.Small` in the Lean project.
[certificate](Small.lean) proves the [FSCD certificate proposition](../../../jca/paper/sections/one.tex) (`prop:certificate`).
The input is a nontrivial ranked signature with a ground tree, an arity
bound r, a prefix of length n and a graph of m nodes containing the
premise and conclusion. A [graph](Bounds.lean) is a list of terms
closed under immediate children. Equal terms may share a single entry.
Following a child strictly decreases the depth under any ground assignment.

An answer by equations exists exactly when a scoped term strategy passes
the MGU test and fits in one graph of at most K nodes, where

```
L = (2n + m)(n + 1)
M = 2nL + m
K = M + n + (Mr + n)(M + n + 1).
```

L bounds the depth at a new ground witness. M counts the constructor
terms we need to remember after a second unification. The last term in K
pays for rebuilding everything we did not inspect. These estimates count
all coordinates, including existentials, in n. They allow repeated marks.

## How can a shortened premise still force a binding?

[Guided unification](../Unification.lean) supplies both an idempotent MGU
and a path for every binding. A path descends through equal constructors
until a variable faces a different term. A satisfying assignment rules
out a proper occurrence of the variable in that term. Each step removes
one variable from the system.

Mark the values of all coordinates, inputs and written nodes at the
witness. [Paths](Paths.lean) proves that a segment between consecutive
marks exists inside any nonvariable term with that start value. A hole
in its interior would already be marked. Thus reading the endpoint
commutes with substitution. [Trace](Trace.lean) records at most one such
request per binding and start value, since depth decreases on a descent.

[Projection](Projection.lean) keeps a written constructor whenever its
value occurs at a written constructor. Otherwise it packs just the
requested endpoints. [Pack](Pack.lean) uses the first two children of
a branching symbol. On a monadic signature all requests at the same
value coincide, so one endpoint suffices. With no requests we use a
constant. The projection commutes with every substitution that preserves
the old valuation, including all recorded bindings.

[Force](Force.lean) takes an **arbitrary** assignment satisfying the
shortened premise. Equality at a retained constructor forces equality of
each child. Equality at a pack forces equality of every selected endpoint.
Following the recorded segments therefore proves each shortened binding
in order. The old bindings made every conclusion an identity, and
commutation transports these identities. Consistency uses the projection
of the original witness. [Depth](Depth.lean) counts marks below the
current value to bound the depth, and [shorten](Written.lean) puts the
construction back into the original equations and prefix.

## Why the count stays polynomial

One path through the shortened witness has length below L.
[Pointers](Pointers.lean) stores a binding as an original subterm.
A variable alias points directly to the current unbound representative.
Looking through a variable exposes a constructor or that representative.
Each descent therefore records at most two original constructors.
[Inspect](Inspect.lean) proves the bound over the entire run and shows
that the rebuilt premise forces the final pointer equations.

[Reconstruction](Generators/Reconstruction.lean) keeps the values of
recorded constructors under the second MGU. Residual variables act as
rigid letters. The other constructor values shrink to a constant. Each
omitted subtree can be rebuilt from its own inputs by choosing a matching
generator before exposing a constructor. The [control](Generators/Controls.lean)
shows why equal values can need different expressions in different scopes.
There are at most Mr+n sites, counting every child of a recorded node and
every strategy root. Each site needs at most M+n+1 values in its own
[table](Generators/Graph.lean).

The final pointers determine all inputs from the residual ones.
A pointer to a constructor strictly decreases the **original** ground
size at each input dependency, even if compression made two values equal.
A variable pointer ends at a rigid letter. This justifies the induction in
`Rebuild.determined`. [share](Small.lean) applies the resulting identities
to the original conclusion. The proof establishes the certificate size
and the logical verifier criterion. It does not time a DAG unifier.

## Several implications with a common witness

[Common](Common.lean) starts with one answer instance that satisfies
every premise at once. Specializing to it makes the non-input parameters
ground without losing any of the premises. When the premises mention
only universal inputs, their joint satisfiability suffices. Play the
answer strategy against that joint input. This works with interleaved
quantifiers as well.

[Pool](Pool.lean) runs each premise separately and pools the requests
made at a mark. All k runs refer to the same ground values. With m nodes
across all written equations the depth bound becomes

```
L = (2n + m)(kn + 1).
```

[Volume](Volume.lean) derives `joint_certificate`. The test needs one
unification of all the instantiated premises to check consistency.
For relevance, each conclusion uses the MGU of **its own** premise.
Using the joint MGU there would test too few cases.

The bound for the unshared trees is n times the sum of the first L
powers of r, starting with 1. For a monadic signature this gives at
most nL. For branching signatures a polynomial shared bound is impossible
in general. The [tiling family](../Tiling/README.md) forces exponentially
many distinct subterms even with two compatible premises.

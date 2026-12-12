# Lattice indices, coordinate scope and witness synthesis

The [manual](../../../doc/invargent-manual.tm#L682) lets a program declare
generators and comparisons. It can leave two generators incomparable.
A model is a nontrivial bounded distributive lattice with an interpretation
of the declared generators. Both readings below require every declared
comparison to hold. They differ in which other comparisons they rule out.

## What does the extra bit buy?

[Bits](Bits.lean) models the [SMT prelude](../../../src/Smt.ml#L439).
For k declared generators the value of A has k+1 bits. The fixed bit
for B says whether B ≤ A is declared. The extra bit says whether A belongs
to a chosen upward closed set. Join and meet use bitwise OR and AND.
`Order.faithful` recovers the declared order at every choice of extra bit.

[Decision](Decision.lean) proves two equivalences for comparisons between
arbitrary lattice terms. Equality uses both directions of comparison.
The model class for these equivalences requires the following condition.

> If a generator lies below a finite join of generators, it lies below
> one of the summands. The empty join excludes bottom generators.

* `sat_iff` decides whether a conjunction holds at some assignment
  in some model. [Oracle](Oracle.lean) shows that each principal up-set
  must admit an assignment. When k is zero, the empty up-set must do so.
* `valid_iff` decides whether a conjunction implies a comparison in
  every model, at every assignment. If the premise is satisfiable,
  `prop_iff` reduces entailment to the Boolean test used by
  [LatticeLogic](../../../src/LatticeLogic.ml#L307).

The model may be infinite. To preserve a failed comparison x ≤ y, start
with x on one side of a [cut](Separate.lean) and y on the other.
For each subterm needed by a join, put its value on one side or the other.
Distributivity guarantees that one choice preserves the separation.
The resulting Boolean point supplies the extra bit.
[Principal](Principal.lean) repeats the construction for each A, starting
opposite the join of all generators B with A ≰ B. These k further points
preserve the negative conditions. [Projection](Projection.lean) packs
them into a bitvector. The converse uses the bitvectors themselves as
a powerset lattice.

### If the negative rule has just two summands

The [interface](../../../src/LatticeLogic.mli#L8) states a condition
on A ≤ B ⊔ C. If B and C range only over single declared generators,
the rule is weaker. If they may denote joins of generators, induction
gives the finite rule above, with bottom excluded separately.

[Binary](Binary.lean) uses four unrelated generators in a six-point
powerset. Each of B, C and D has one private point and covers one point
of A.

| A | B | C | D |
|---|---|---|---|
| {0,1,2} | {0,3} | {1,4} | {2,5} |

All the binary exclusions hold. Yet A ≤ B ⊔ C ⊔ D. The inference kernel
and the independent checker both reject this requirement, in agreement
with the finite rule. [The control](join-control.ml) also tests the two
positive variants A ≤ B and A ≤ D. The intended scope of the negative
rule determines which specification to use.

[Boundary](Boundary.lean) proves the exact test for the two classes of
models to coincide. For each A form the set of generators B with A ≰ B.
Can we select at most two elements of this set so that each member is
below some selected element? The answer must be yes for every A.
[Cover](Cover.lean) shows why three generators always pass.
`checkCover` decides the criterion on any given order.

[PairDecision](PairDecision.lean) implements the literal binary
specification too. Give each generator and pair of exclusions their own
Boolean witness. A missing summand stands for bottom. One additional
point suffices to distinguish a failed conclusion or witness nontriviality.
[Pairs](Pairs.lean) proves both directions by taking the product of
these Boolean models. The procedure uses at most 1 + k(k+1)² Boolean
queries. This count leaves the cost of answering each query open.

## Binding time matters

[Capture](Capture.lean) covers the [two regression cases](../../../src/CheckerTest.ml#L2990)
for a declared constant A. In the outer world let e = A, or e = f ⊓ A
with f also existential. An inner inhabitation query asks for ⊤ ≤ e.
The requirement fails when the outer symbolic bit of A is zero.
Substituting A inside the new world makes both requirements succeed.
A fresh [pinned alias](../Symbolic/Coordinates.lean) preserves the outer
value. An ordinary closed existential mentioning A also cannot take the
direct satisfiability shortcut.

The open-world equivalences above concern conjunctions and Horn
implications. [Evaluate](Evaluate.lean) decides more general formulas in
the bitvector model. Quantifying over bitvectors alone can give values
that no lattice term denotes uniformly.

## A complete search for one hidden index

[Least](Least.lean) takes a premise, a list of required comparisons,
a name to fill and a scope. A witness is one lattice term in the visible
names and declared generators. The same term must satisfy all the
comparisons in all models of the premise. The caller chooses the scope
before the result is opened. Exclude the hidden name from that scope.

1. Enumerate [Boolean rows](Samples.lean) over the names and generators
   in play. Keep rows satisfying the premise where setting the hidden
   bit to zero would fail a required comparison.
2. For each such row take the meet of its true visible names and
   generators. Join those meets. [Monotonicity](Monotone.lean) forces
   every successful term to be true wherever this term is true.
3. Check the term once. At any remaining row, zero works by construction.
   [Conflicts](Conflicts.lean) proves that failure on a satisfiable
   premise is equivalent to two rows. The lower forces one, the upper
   forces zero, and every visible bit in the first is at most its value
   in the second. The two rows may be identical.

`quick` returns bottom on an impossible premise. On a live premise
it checks the proposed term by propositional implication.
`fast_iff` and `quick_sound` prove completeness and soundness.
The search enumerates rows and can take exponential space. It is a Lean
reference algorithm. The [production search](../../../src/LatticeLogic.ml#L758)
also tackles coupled variables and uses bounded pools and search budgets.

## Replay

From the repository root run

```sh
cd lean
lake build InvarGenT
lake env lean --stdin <<'LEAN'
import InvarGenT
open InvarGenT.Lattice Pair.Control
#eval (Pair.satisfiable [three], sat [three])
#eval (Pair.entails [three] ⟨.top,.bot⟩, valid [three] ⟨.top,.bot⟩)
open InvarGenT.Lattice.Search Examples
#eval [(quick [] complement 1 [0]).isSome, (quick [] identity 1 [0]).isSome,
       (quick [] identity 1 []).isSome, (quick [] between 0 []).isSome]
LEAN
```

The first two lines give `(true, false)` and `(false, true)`. An
inconsistent premise entails ⊤ ≤ ⊥. [The last line](Examples.lean) gives
`[false, true, false, true]`. Complement needs an antitone dependency.
Identity needs the argument in scope. The relay admits Dev ⊔ Ops.

For the independent OCaml controls, start in the repository root.

```sh
dune build src/invargent_shared.cma
ocaml -I +unix -I "$(ocamlfind query num)" \
  -I _build/default/src/.invargent_shared.objs/byte \
  unix.cma nums.cma _build/default/src/invargent_shared.cma lean/InvarGenT/Lattice/join-control.ml
```

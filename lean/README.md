# Lean targets for InvarGenT and JCA

I would start with the ICFP checker and the forward direction of Chapter 3.
They meet at the same question. Given an annotated expression and a proof
of its generated obligations, how do we build its typing derivation?
The FSCD paper offers a second, more self-contained project in finite trees.

The development uses Lean 4.19.0 and Std.
From the repository root run

```sh
cd lean
lake build
```

The default target [Audit.lean](Audit.lean) imports both libraries.
Warnings fail the build. The audit checks the axiom dependencies of
theorem declarations, including compiler-generated lemmas, and safe
axioms in the new modules. It allows only `propext`, `Classical.choice`
and `Quot.sound`. Lake imports the binary parser and marker proofs
directly from the original notes, without their Mathlib project.

## ICFP 2027 and Chapter 3

[Obligation.lean](InvarGenT/Obligation.lean) proves that splitting preserves
validity and that a successful family of queries implies the original
formula. Atoms and binders have their meanings in the model. Universal
variables index the family of queries. The proof treats conjunctions under
an existential as a single goal. Otherwise the two halves could use
different witnesses. Preprocessing has a proof relation for one-point
elimination, constructor decomposition and explicit witnesses. A defining
predicate for a witness needs a proof that it has a solution. An impossible
definition would make the new universal obligation vacuous.

[DatatypeInvariants.lean](DatatypeInvariants.lean) proves the
[datatype-invariant lemma](../doc/icfp27/sec-checker.tex#L86).
A ground constructor instance relates its result index to its field indices.
Two premises connect the proof to a language and a checker.

* `Unfolds` says that each value at an index admits one such instance with
  inhabited fields. The same value may inhabit several indices.
* `Rounds` says that the initial facts hold everywhere and each next round
  follows from the previous facts on the fields. A solver can miss a bound.
  The theorem only needs evidence for the bounds it keeps.

`datatype_invariants` proves every round true of every such value.
`exact_rounds` discharges the second premise for ideal semantic entailment
over a candidate pool. The [OCaml loop](../src/Checker.ml#L1757) retains
old bounds and adds new ones on successful solver queries. A proof about
that loop would also have to relate its queries to the ground instances.

Three examples mirror [checker tests](../src/CheckerTest.ml#L280).
Round one still permits the index −1 for Cargo. Round two excludes it
through the Packet field. Adding a constructor Owed at −1 keeps that index
possible forever. For Tower, a single cyclic value at all integer indices
satisfies the unfolding premise. No sound round can infer nonnegativity.

### From obligations to expressions

[Pattern.lean](InvarGenT/Pattern.lean) proves both directions for the
downward fit test and the upward binding premises. [Typing.lean](InvarGenT/Typing.lean)
defines inductive judgments for expressions, clauses and guards.
[Generation.lean](InvarGenT/Generation.lean) defines a separate recursive
generator. Its `gen_iff` theorem proves equivalence at each ground valuation
with the scheme choices fixed. `checked_expression` composes the forward
direction with solver acceptance.

[Controls.lean](InvarGenT/Controls.lean) checks the change from an impossible
constructor arm to a reachable one when the scrutinee type changes. It
also locates the exact cut where a numeric guard becomes feasible, rules
out an empty recursive scheme and instantiates a local identity twice.

The core groups type and integer parameters separately. A scheme denotes
a set of ground types. Constructor declarations carry their interpretations.
The expression already contains the selected recursive schemes and the
constructor patterns for package openings. Only a direct negative body
skips the fit test here, including with guards as in the paper. The OCaml
checker's `single_assert_false` also examines certain nested bodies and
requires an empty guard list before it skips the test.

[Program.lean](InvarGenT/Program.lean) proves
`checked_programs_are_typable` for lists of annotated definitions.
It covers pattern exports, primitive contracts, recursive definitions,
tests, and retries with stronger premises. A published type selects an
instance of the right-hand side before the match reveals its hidden
indices. [ProgramControls.lean](InvarGenT/ProgramControls.lean) rules out
exporting a hidden field as a Boolean when an integer field is possible.
The value restriction here asks for at most one ground type for a
non-value and each of its exports. The OCaml check uses the stronger
syntactic condition that each type be closed.

For the invariant rule, distinguish the index of an actual argument from an index the solver
can choose. The [free-witness regression](../src/CheckerTest.ml#L786)
illustrates the risk. Choosing −1 makes a Packet premise false and can hide
a bad function body. The [checker](../src/Checker.ml#L549) tracks witnesses
from enclosing definitions too.

The proof of [acceptance](../doc/icfp27/sec-checker.tex#L110) in this
model assumes sound solver answers and a fixed signature. Relating the
OCaml generator, simplifier and SMT translation to the model remains open.

### Typing under a constraint

[Contexts.lean](InvarGenT/Contexts.lean) introduces a derivation shared
by all valuations of a constraint. The Hide rule extends a context with
fresh coordinates and requires a witness above every old valuation.
The result type and environment are pulled back along the projection,
so neither can mention the new coordinates. Pattern bindings and guard
indices likewise extend the context only inside the arm.

[Reduction.lean](InvarGenT/Reduction.lean) proves `correctness`, the
[Theorem 3.1](../doc/lukstafi-phd-thesis.tm#L2909) statement for this
core. The constraint generated for an expression suffices to derive its
typing. The proof builds one derivation by induction on the expression,
retaining all witnesses allowed by each subgoal. Conversely, realizing a
derivation at any valuation gives validity of the generated formula there.
Types, environments and constraints are interpreted families. This does
not establish syntactic definability in a chosen first-order language or
completeness of inference for unknown schemes.

### The predicate at package introduction

[Packages.lean](InvarGenT/Packages.lean) distinguishes two uses of χ in
[thesis Table 3.13](../doc/lukstafi-phd-thesis.tm#L3265). The binary
constructor predicate relates the payload type to the package parameter.
`pack_iff` checks it on every actual return. `opening_iff` makes the
payload universal for the consumer, with its result type already fixed.

The [ExAbs proof](../doc/lukstafi-phd-thesis.tm#L7426) assigns the **unary**
predicate the solution α = τ′. Treat it as a fresh auxiliary. For a
normalized abstraction, `exAbs_iff` proves the rule with this equality
and `marked_iff` gives the [draft's version](../doc/icfp27/sec-types.tex#L152)
with the parameter left existential. The latter returns a semantic family
of parameters. To write the former as syntax one needs an in-scope term
for that family. Neither theorem handles the normalization pass itself.

Reading the unary predicate as “there exists a payload satisfying the
binary predicate” adds a requirement. In `projection_is_stronger` the
only arm has guard 1 ≤ 0. The function returns no package, so it can
have an empty result fiber. At an actual return, `live_pack` checks
both the payload and the parameter. `no_escape` rules out returning an
arbitrary hidden payload at a fixed type.

### Safety of finite runs

[Loading.lean](InvarGenT/Loading.lean) proves `checked_safety`. Start in
a checked program with well-typed primitive bindings and initial
environment. Follow any finite prefix of successful installations, then
enter a definition or a test. No expression reached from there can be
`assert false`, fail a numeric assertion or supply a primitive argument
outside its declared domain. We require constructor coverage, sound
invariant rounds and primitive results that meet their contracts.

* [Heap.lean](InvarGenT/Heap.lean) defines value typing by the greatest
  consistent relation on heap addresses and types. One observation gives
  the `Unfolds` premise. [Match.lean](InvarGenT/Match.lean) derives the
  clause premises from a match that inspects only constructor identities
  and fields.
* [Recursion.lean](InvarGenT/Recursion.lean) constructs a consistent
  relation for all instances of a recursive scheme together. In the
  concrete tower example the heap has only one address.
* [Evaluation.lean](InvarGenT/Evaluation.lean) proves preservation for
  successful finite evaluations. [Safety.lean](InvarGenT/Safety.lean)
  separately covers visits to subexpressions, even ones that never
  return. A guard can be visited before checking its inequality.

[Retry.lean](InvarGenT/Retry.lean) supplies a complete example. An
unrestricted Packet wrapper calls a primitive requiring a nonnegative
index. Lean refutes the first check, validates the retry, constructs a
trace reaching the call, applies the safety corollary there and exhibits
the result of the test.

The semantics uses mathematical integers and an immutable heap. It
allows any matching arm with true guards. Recursive allocation covers
closures, constructors, literals in fields and variable references.
It leaves out evaluation of more general recursive right-hand sides.
The safety statement does not guarantee progress, match exhaustiveness,
termination, or safety under native overflow or effects.

## FSCD 2027 and Chapter 4

[Prefix.lean](Prefix.lean) proves (2) ↔ (3) of the
[prefix criterion](../jca/paper/sections/prelim.tex#L111) in strategy
semantics. For any finite prefix, a strategy can always produce instances
of a given tuple pattern exactly when each universal coordinate is a bare
parameter absent from all earlier coordinates. The theorem assumes a
ground tree and two distinct ranked symbols.

The key step is `Pattern.recover`. Even a deeply nested occurrence fixes
a parameter once the enclosing tree is known. Two input tapes agreeing
up to the universal move must give the same earlier output. Changing that
one input therefore rules out every earlier occurrence. Conversely,
`legal_assign` lets us fix all other parameters in advance.
`specialize` preserves a chosen witness and keeps every play inside the
old relation, so relevance carries over. This works for a common witness.
Separate witnesses can disagree on the parameters to fix.

The file stops before the syntactic presentation by equations in (1) and
the unifier test in the [term strategy lemma](../jca/paper/sections/one.tex#L25).
It also proves both sides of the [Proposition A.11 counterexample](../jca/agent-collab/thesis-review-1.md#L38).
For the repaired [Theorem 4.5R](../jca/agent-collab/thesis-review-2.md#L23),
extend recovery to side expressions at nested addresses. Freeze their values
at the enclosing type move, then compose with the existing
[separation of side games](../jca/agent-collab/thesis-review-2.lean#L46).
The original Theorem 4.5 has a [counterexample with two live branches](../jca/agent-collab/thesis-review-2.md#L10).

### Which FSCD proof to tackle next?

The [mechanization table](../jca/paper/sections/appendix.tex#L539) and
[issue 359](https://github.com/lukstafi/invargent/issues/359) point to
three different levels of commitment.

| Target | First statement worth checking | What remains |
| --- | --- | --- |
| [Agreement in every mode](../jca/paper/sections/appendix.tex#L174) | Define the actual decoder and prove agreement for a patched hypothesis slot in the expected mode and every other mode. | Handle markers and end uses in the counting algebra. Feed the result to [interpret_context](../jca/agent-collab/round-25-marker.lean#L168). |
| [One-implication NP upper bound](../jca/paper/sections/appendix.tex#L269) | Show that the retained paths force each rebuilt binding, starting from the recorded unification run. | Prove alignment, count shared nodes with an explicit polynomial, and justify the scope of rebuilt placeholders. A depth bound alone allows exponentially many nodes. |
| [Two compatible premises](../jca/paper/sections/appendix.tex#L517) | Derive the port classification assumed by [twins](../jca/agent-collab/round-46-probes.lean#L66) from an explicit table. | Connect all array maps and rotations to the tiling instance in both directions. |

I would take agreement first for a bounded contribution to the binary
reduction. I would take the NP upper bound first for a mathematical audit.
The danger there is assuming that a transformed premise still forces a
binding merely because the chosen witness still satisfies it.

## A separate arithmetic project

[Review 66](../jca/agent-collab/thesis-review-66.md#L8) gives a compact
alternative. Prove that every public polyhedral typing covering the caller
`(N, N²)` needs at least ⌈(N+1)/2⌉ facets. Each of the N+1 orbit contacts
lies on a facet and no line covers three contacts. Then formalize the
folded upper bound with fresh child witnesses. This would isolate the
benefit of private indices without first building the positive-realization
theory needed for the [caller coverage result](../jca/agent-collab/thesis-review-65.md#L22).

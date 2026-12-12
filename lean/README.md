# Lean targets for InvarGenT and JCA

The first library connects generated typing obligations to derivations
and execution in a core of InvarGenT. The second studies the finite-tree
constraints behind inference. It includes the FSCD reductions, the
prefix criterion and the polynomial certificate theorem. A separate
[arithmetic development](JCA/Arithmetic/README.md) counts the inequalities
needed by public and lifted recursive typings.

The development uses Lean 4.19.0 and Std.
From the repository root run

```sh
cd lean
lake build
```

The default target [Audit.lean](Audit.lean) imports both libraries.
Warnings fail the build. The audit checks the axiom dependencies of
every safe declaration in the new modules, including definitions,
private helpers and compiler-generated lemmas. It allows only `propext`, `Classical.choice`
and `Quot.sound`. Lake imports the binary parser and marker proofs
and the independent tiling probes directly from the original notes.
It also imports the shared-opening results of thesis reviews 33, 35 and 39.

## ICFP 2027 and Chapter 3

Start with the [executable integer checker](InvarGenT/Indexed/README.md).
It takes append from an annotated recursive definition through invariant
inference, arithmetic checking and derivation to a concrete execution on
arbitrary lists. Lean also proves why the unbounded scheme needs the
invariant and why a shorter return type fails.

* The [symbolic checker](InvarGenT/Symbolic/README.md) uses named
  variables. It simplifies and splits obligations and checks supplied
  witnesses. The [integer solvers](InvarGenT/Linear/README.md) include
  exact projection with alternating quantifiers.
* [Rational indices](InvarGenT/Rational/README.md) covers linear transfer,
  including quantified finite type trees. A countermodel shows how a
  hidden index in a type witness can invalidate nonlinear transfer.
* [Bounded distributive lattices](InvarGenT/Lattice/README.md) covers
  the finite-join and two-summand rules, the bit-vector encoding,
  and synthesis of a scoped term for a single unknown.
* [Signed words](InvarGenT/Native/README.md) gives an accepted program
  reaching a failed assertion on OCaml, the exact interval responsible,
  a replay and a sufficient range check.

### Interpreted obligations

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

[The finite search](InvarGenT/Closure/Families.lean) lists all ordered
pairs of numeric parameters and zero. It checks each proposed bound
against all constructors of the family, allowing the solver to drop
non-numeric guards. [Iteration](InvarGenT/Closure/Iteration.lean)
proves stabilization in at most the size of the pool plus one final
test. `checked_with_search` supplies the invariant premise of the
safety theorem from the successful queries. In the [example](InvarGenT/Closure/Example.lean)
Packet acquires a bound in round one and Cargo in round two.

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

[Witness scopes](InvarGenT/Invariants/README.md) distinguish the
argument facts at a fixed universal input from the set of admitted
inputs. A guard `n = k` can let a solver select an empty domain through
a witness k, even when the guard belongs to an enclosing definition.
The Lean proofs include a sufficient test for mixed guards.
The [OCaml controls](InvarGenT/Invariants/guard-control.ml) use the
unchanged production checker. None of these examples exhibits a run
reaching a failed assertion.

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

### Several typings of a single result

The [shared-opening extension](InvarGenT/Shared/README.md) adds a rule
to the core. One call can check at several instances. Each instance may
use different private witnesses for the same observed integer.
Lean derives the recursive scheme of the staged example, refutes the
ordinary derivation and follows the circular control to a failed
assertion. A separate decision procedure characterizes safety of a
client testing a hidden number for zero.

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

[Presentation.lean](JCA/Presentation.lean) completes (1) ↔ (2) ↔ (3)
by writing a constraint for the pattern. A universal parameter becomes
a reference to its input coordinate. Every other parameter can take
an arbitrary value before play begins. The proof checks equality of
the two projected relations as well as validity of the presentation.

### Answer tests and small certificates

[Terms](JCA/Terms.lean), [Pivot](JCA/Pivot.lean) and
[Unification](JCA/Unification.lean) derive an idempotent MGU from a
satisfying assignment by recording a bounded sequence of disagreements.
The MGU fixes every other unifier on the right. Ground separation then
turns semantic entailment into syntactic identity after unification.
[Answers](JCA/Answers.lean) proves the [pattern lemma](../jca/paper/sections/prelim.tex#L65)
for a nonempty family of implications. [Strategy](JCA/Strategy.lean)
proves the [one-implication criterion](../jca/paper/sections/one.tex#L25).
[Controls](JCA/StrategyExamples.lean) show why shifting a quantifier
can make a projection impossible and why two separate witnesses need
not permit one specialization.

The [certificate proof](JCA/Certificate/README.md) constructs a new
scoped strategy with a polynomial number of shared nodes. It derives
the alignment of selected paths and the binding equations forced by
the rebuilt premise. See [certificate](JCA/Certificate/Small.lean) for
the exact statement.

The [common-witness variant](JCA/Certificate/Volume.lean) bounds the
depth when each premise can use the same instance. For a chain of
input-only premises under an initial universal block,
[chain_iff](JCA/Nested/Chain.lean) proves that pointwise feasibility
and a witness for each premise suffice. It also gives a rigid unification
test. [Crossing](JCA/Nested/Crossing.lean) exhibits the failure when
neither premise implies the other.

[Answer synthesis](JCA/Decision/README.md) supplies an executable
solver for a single implication. It parses a finite signature and a
quantified list of coordinates and returns equations for a successful
answer. The guide also covers common witnesses and the search for
separate witnesses.

The [graph checker](JCA/DAG/README.md) reads the question and the
strategy as bitstrings and checks them without expanding shared terms.
It includes a polynomial work bound and a polynomial bound on the
length of a successful certificate for one implication.

### Monadic signatures

The [word compilers](JCA/Direct/README.md) answer the
[question about polynomial reductions](../jca/paper/sections/conclusion.tex#L25)
in the paper. With at least two unary symbols and a constant, joint
abduction with or without a prefix and systems of word equations reduce
to one another over the **same alphabet**. The proofs give polynomial
output sizes and explicit work bounds for written inputs with unit-cost
operations on individual names and indices.

* The [leaf graph](JCA/Monadic/README.md) reduces a universal test to
  component membership and one joint witness per row. It leads to a
  single word system. A second proof by elimination yields an executable
  solver with at most one unary letter.
* The [marker argument](JCA/Words/README.md) goes from words to
  implications. Each premise and conclusion can be a single equation.
  The [reverse compiler](JCA/LowerRun/README.md) also gives prefix
  elimination by composing the two directions.
* With [two quantified rows](JCA/Tandem/README.md), one implication
  and a partial example already express arbitrary word equations.
  [Three plain rows](JCA/Groups/README.md) suffice without a prefix.
  Each version can force exponential answer graphs on linear inputs.
* For one letter, [length certificates](JCA/Unary/README.md) and
  [SAT replay](JCA/Direct/Replay.lean) avoid guessing expanded answer
  terms. A [linear family](JCA/Direct/Doubling.lean) forces exponentially
  many constructor nodes even in a shared graph of answer equations.
* With [constants alone](JCA/Constants/README.md) Lean proves the
  reduction from colouring, computes maximal and principal answers,
  and checks certificates with a polynomial work bound.

### One implication with few inputs

The [colouring reductions](JCA/Colouring/README.md) verify both
constructions in the paper. With an input-only premise, the number of
universal inputs visible to the outputs can drop from six to **two**.
One fixed equation in the premise and one equation in the conclusion
suffice. When all outputs can see at most the same **one** input,
`Single.solve_iff` gives an executable solver. The [3-Partition
reduction](JCA/Partition/README.md) covers monadic signatures. For its
family, allowing a branching constructor changes the shortest successful
premise from mB equations to one when mB is positive.

### From rigid equations to two implications

[System.reduction](JCA/Chains/Reduction.lean) starts from any finite
system with ground hypotheses over constants and one binary symbol.
Its output has two implications with one equation on each side.
The [source construction](JCA/Chains/README.md) also bounds a circuit
storing the eight output terms. The external hardness result for the
source problem and construction time remain separate questions.

* [Agreement](JCA/Agreement.lean) instantiates the binary parser with the
  counting algebra in [Appendix B](../jca/paper/sections/appendix.tex#L174).
  Each available slot agrees with the atom in every mode, including for
  end uses and arbitrary protected payloads. [Quotient](JCA/Quotient.lean)
  recovers a common substitution before projecting to each congruence.
* [Rows](JCA/Rows.lean) forces distinct slot parameters and excludes them
  from protected coordinates. [Replay](JCA/Replay.lean) freezes the other
  parameters and constructs new witnesses in stage order. Both original
  witnesses may disagree on every nuisance parameter.
* [Moves](JCA/Moves.lean) converts a congruence derivation to two lists.
  [Construction](JCA/Construction.lean) builds one tuple pattern that
  satisfies both implications. The [finite construction](JCA/Instance/README.md)
  numbers the slots and emits packed equations.
  [BinarySignature](JCA/BinarySignature.lean) transfers the equivalence to
  answers by equations over exactly one binary symbol and one constant.

[Padding](JCA/Branching/README.md) extends the hard family to any
signature with a branching symbol and a constant. A fixed interpretation
of a binary constructor by a term using a higher-arity constructor can
introduce new answers on other instances. The guide gives the precise
impossibility theorem and its two-row control.

[The translation to programs](JCA/Programs/README.md) turns two
implications into one nonrecursive two-clause match. It preserves the
whole relation of argument and result types of live schemes, allowing
the clauses to have different witnesses. `Fixed.executable` starts
from the rigid equation problem and ends at the InvarGenT typing rules.
The guide also contrasts the principal scheme for `slot` with the
absence of a principal scheme for `example43`.

### Two compatible input-only implications

[The torus compiler](JCA/Tiling/README.md) proves the equivalence with
tiling a square of side 2ⁿ. Its equations have depth at most one.
The premises have a common instance. One variant supplies the complete
instance in a shared chain of 3n+1 ground trees. Even with these short
inputs, the diagonal family forces exponentially many distinct subterms
in every answer pattern.

The reductions verify mathematical equivalences. Where a size bound is
given, the proof guides specify what is counted. The proofs assume no external hardness
theorems. Work bounds apply only to the specified metered programs.

### Thesis and arithmetic

[Prefix.lean](Prefix.lean) includes the [Proposition A.11 counterexample](../jca/agent-collab/thesis-review-1.md#L38).
The original Theorem 4.5 has a [counterexample with two live branches](../jca/agent-collab/thesis-review-2.md#L10).
[Theorem 4.5R](../jca/agent-collab/thesis-review-2.md#L23) keeps the
type equations and their shared witnesses while checking the side
conditions. [The combination proof](JCA/Thesis/README.md) treats both
type-carrier cases. The exhaustive stream assumes a covering source
of written candidates and sound, covering side enumerators. There is
also an executable checker for finite side models.

The [quadratic caller](JCA/Arithmetic/README.md) from
[review 66](../jca/agent-collab/thesis-review-66.md) has public optimum
N+2 facets. For N = 1024 a lift with fresh openings uses 23 inequalities.
Any lift in the single affine update model needs at least 33.

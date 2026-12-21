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
It also imports the shared-opening and guard-cut results of thesis reviews 33, 34, 35, 36, 39 and 40.

## Checking paper declarations

After `lake build`, run `python3 -B check_paper_declarations.py` from
`lean/` with Python 3.11 or later. Lean checks each name and its defining
module in the FSCD tables `tab:one-mech` and `tab:des-mech`, the JCA README
tables under `## Declaration map`, the ICFP appendix and the Lean paragraphs
of the ICFP checker section. The ICFP preamble defines two macros.
`\leandecl[Namespace]{Module}{Name}` prints `Name` and records the full name
`InvarGenT.Namespace.Name` and the defining module for the check; the appendix
omits the namespace and prints names relative to `InvarGenT`.
`\leanmod{Module}` prints a module name and checks that `InvarGenT.Module`
exists. The script refuses any other file of the ICFP paper that uses
these macros, nested inputs included. It also compares the Lean
workflow's pull request paths with these maps, every file the ICFP paper
inputs, the Lake library roots and all the local sources they import. Run `python3 -B test_paper_declarations.py`
to exercise the missing-name, wrong-module, unread-section and missing-path
diagnostics.

## Where to start

| Question | Proof and scope |
| --- | --- |
| What does checker acceptance guarantee? | [Typing](InvarGenT/Program.lean), [finite-run safety](InvarGenT/Loading.lean) and [ordered execution](InvarGenT/Progress/README.md) in the core. The [native counterexample](InvarGenT/Native/README.md) exhibits the overflow proviso. |
| Can two rigid equations express halting? | [Yes](JCA/FixedAlias/README.md), with ground hypotheses, two variables, one constant and a binary symbol. A single ground subtree can carry both machine and input. [One variable](JCA/OneRigidVar/README.md) gives exactly regular tree languages. |
| Do cycles undo the two-implication reduction? | They admit spurious answers in the original construction. [Monitors](JCA/RationalWire/README.md) restore the halting equivalence over rational and arbitrary trees. |
| How hard is monadic abduction? | [Reductions in both directions](JCA/Direct/README.md) preserve the alphabet and have polynomial work bounds. |
| What changes with one example? | [Independent blanks](JCA/LinearExamples/README.md) admit small certificates. With a prefix and branching, [one repeated blank](JCA/Repeated/README.md) can express halting. |
| Which constructor restrictions suffice? | [No sharing in the MGU image](JCA/Restricted/README.md) works at every depth. [Finite profiles](JCA/LocalSlots/README.md) give nonuniform bounds for more general declarations. |
| Can we compute maximal answers? | [All maxima above a seed](JCA/Maximal/README.md) and a height enumeration of global maxima. |
| Which thesis claims need repair? | [Constraint generation](InvarGenT/Reduction.lean), [package introduction](InvarGenT/Packages.lean), [shared opening](InvarGenT/Shared/README.md), [guard cut under disjunction](InvarGenT/GuardCut/README.md) and [Theorem 4.5R](JCA/Thesis/README.md). |

The [halting guide](JCA/Halting/README.md) connects the reductions.
The [diagonal argument](JCA/Turing/README.md) rules out a machine
answering the constructed questions on program codes. A machine-level
closure argument for preprocessing independent target encodings remains
outside this library.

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
  [Simultaneous synthesis](InvarGenT/Multi/README.md) allows each unknown
  its own scope. It includes a three-way join missed by the default
  candidate pool and accepted with a larger pool.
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

The [shared-opening companion note and extension](InvarGenT/Shared/README.md)
states the revised shared-result lemma for the current integer and rational
sorts, maps thesis reviews 33–41 to their exact core results, and records
the transfer boundary to the OCaml compiler.
[Family.terminating](InvarGenT/Shared/Returns.lean) recovers a unique
returned integer and `Common` postcondition from one terminating evaluation
under constructor exclusivity, [Mixed.lean](InvarGenT/Shared/Mixed.lean)
encodes mixed integer and rational public keys over `Rational.Axis.Q`, and
[Controls.lean](InvarGenT/Shared/Controls.lean) proves the review 34/36
bridges, overflow-free and checked native bridges, independent-calls,
non-exclusive, empty-domain, and false-`max` controls.
Lean derives the recursive scheme of the staged example, refutes the
ordinary derivation and follows the circular control to a failed
assertion. A separate decision procedure characterizes safety of a
client testing a hidden number for zero. The [lower-bound note](InvarGenT/Shared/LowerBounds.md)
proves the sharp $m$-round trace bound for review 35's chain and the $2^d$
flat affine-menu bound for review 39's hinged family across all dimensions.
The [uniform-selection companion note](InvarGenT/Uniform/README.md) completes
review 41's piecewise rational-affine open-box selection ([Select.lean](InvarGenT/Uniform/Select.lean))
and transfer/box-cover bridge ([Cover.lean](InvarGenT/Uniform/Cover.lean)),
paired with the executable Z3 direct arithmetic check
([thesis-review-41-uniform.py](../jca/agent-collab/thesis-review-41-uniform.py)).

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

The [progress proof](InvarGenT/Progress/README.md) adds ordered matching.
It distinguishes a typed return, an uncovered match and divergence.
It supplies a coverage checker and shows why recursive allocation
needs a structural condition. The ideal checker admits a hidden self-alias
that OCaml rejects at export.

## FSCD 2027 and Chapter 4

[Prefix.lean](Prefix.lean) proves (2) ↔ (3) of the
[prefix criterion](../jca/paper/sections/prelim.tex) (`lem:prefix`) in strategy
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
[Answers](JCA/Answers.lean) proves the [pattern lemma](../jca/paper/sections/prelim.tex) (`lem:pattern`)
for a nonempty family of implications. [Strategy](JCA/Strategy.lean)
proves the [one-implication criterion](../jca/paper/sections/one.tex) (`lem:strategy`).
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

[Designated parameters](JCA/Designated/README.md) compares escape rules,
bounds scoped certificates and checks the distinction between strong
and weak escape. The [two-call construction](JCA/Designated/Tracks.md)
reduces halting to a single guarded implication with one forbidden read.
[Boundary.lean](JCA/Designated/Boundary.lean) proves the equivalence
for both comparisons and every branching signature. The
[manuscript](../jca/paper/sections/designated.tex) gives the complexity argument.

### Monadic signatures

The [word compilers](JCA/Direct/README.md) prove the
[equivalence with word equations](../jca/paper/sections/monadic.tex) (`sec:monadic`)
stated in the paper. With at least two unary symbols and a constant, joint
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

[Front](JCA/Front/README.md) combines the forward compiler with
[guard elimination](JCA/GuardRun/README.md). [Two plain rows](JCA/PairWords/README.md)
also suffice for the reverse direction. The second row asks only for
a witness. See the metered [two-row](JCA/PairRun/README.md) and
[three-row](JCA/GroupRun/README.md) constructions. The partial example
can use [each blank at most twice](JCA/Twice/README.md).
With one unary letter, [offsets](JCA/Offsets/README.md) suffice.
[OffsetRun](JCA/OffsetRun/README.md) and [BitRun](JCA/BitRun/README.md)
give the respective compiler bounds.

### One implication with examples

[LinearExamples](JCA/LinearExamples/README.md) bounds the shared graph
when each example has independent blanks. A name may recur in another
example. [SampleDAG](JCA/SampleDAG/README.md) checks numbered certificates
with a polynomial work bound. The [repeated-blank family](JCA/Repeated/README.md)
uses one equality between two positions in a single example. Splitting
those positions makes every instance in that family positive.

Without a prefix, [bit probes](JCA/BitPins/README.md) reduce 3-Partition
using logarithmically many examples. With constants alone and a fixed
number of examples, [FixedSamples](JCA/FixedSamples/README.md) gives
a polynomial solver. On infinite free tree domains, [one full ground
example](JCA/PurePin/README.md) suffices for the reduction, even if
the implication mentions only variables. [PureRun](JCA/PureRun/README.md)
counts the work of writing the instance.

### One implication with few inputs

The [colouring reductions](JCA/Colouring/README.md) verify both
constructions in the paper, together with Round 27's three-block initial-data
variant (`PinsData.reduction`), misplaced-pin controls (`PinsControls`), and the
[executable Round 27 companion note](../jca/agent-collab/round-27-colouring.md). With an input-only premise, the number of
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
storing the eight output terms. [Halting.finite](JCA/Halting/Trees.lean)
supplies the source systems from a tape machine. The circuit bound
concerns representation size. The [monitored construction](JCA/RationalWire/README.md)
handles rational and arbitrary trees. [BinaryInput](JCA/BinaryInput/README.md)
accepts bitstrings and searches for answers.

* [Agreement](JCA/Agreement.lean) instantiates the binary parser with the
  counting algebra in [Appendix B](../jca/paper/sections/appendix.tex) (`lem:allmodes`).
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

[Halting.inhabits](JCA/Halting/Programs.lean) lets a machine fix
the declarations except for one ground subtree in one consumer index.
[Restricted](JCA/Restricted/README.md) and [LocalSlots](JCA/LocalSlots/README.md)
separate height, arity and sharing restrictions.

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
type-carrier cases, and the [Review 2 correspondence note](../jca/agent-collab/thesis-review-2-correspondence.md)
maps §1 line by line against `JCA/Thesis` and [`Review2.lean`](JCA/Thesis/Review2.lean).
The exhaustive stream assumes a covering source
of written candidates and sound, covering side enumerators. There is
also an executable checker for finite side models.

The [quadratic caller](JCA/Arithmetic/README.md) from
[review 66](../jca/agent-collab/thesis-review-66.md) has public optimum
N+2 facets. For N = 1024 a lift with fresh openings uses 23 inequalities.
Any lift in the single affine update model needs at least 33.

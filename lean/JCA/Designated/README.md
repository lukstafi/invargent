# Designated parameters in equational JCA

Run `lake build JCA.Designated` from `lean/`. The names below live in
`JCA.Designated`. Start with [Controls.lean](Controls.lean) for small
executions. The proofs use Lean and Std.

## What the answer means

`U` marks universal positions of a finite public prefix. `T` marks positions
replaced during validity. `K` marks positions tested for escape. Set
`K = T` for a single set of designated parameters. A matrix can use
additional private names of any type. On **ordinary rows**, these names
are existentially projected. Each implication needs a consistent row,
and the conclusion must hold on every such row. Both tests use the
original matrix and all public coordinates, including `T`.

* `Trailing` moves `T` and the private names to a final existential block.
* `Leading` quantifies every private name universally before the original
  prefix. A witness for each position in `T` is a term over its permitted
  names. Substitution is simultaneous. When one witness reads another
  replaced position it receives that position's original game value.
* `Escape` tests the original syntax. `.weak` exempts individually valid
  atoms. Otherwise each universal of an atom involving a designated
  name must have a permitted designated partner there. `.strong` asks
  for an oriented idempotent substitution and checks each designated
  head against all universals of its equation. `.both` imposes both.
  `reflexive U` is the thesis comparison u ≤ k. `strict U` implements
  the transcription's alternative k < u. Strict inequalities cross
  at least one alternation.

See [Games](Games.lean), [Leading](Leading.lean), [Escape](Escape.lean)
and [Round 19](../../../jca/agent-collab/round-19-designated-parameters.md).
The nontriviality hypothesis `Alphabet rank` supplies one finite ground
tree and two distinct root symbols. The signature is single-sorted.

## Executable checks and synthesis

| Result | Scope |
| --- | --- |
| `Information.criterion`, `Information.solve_iff` | One MGU decides a game with independent inputs and arbitrary observations. The solver takes a finite enumeration of the names. |
| `leading_generic`, `with_iff` | Equivalence with term strategies over independent input letters. Readable moves supply whole values. |
| `testWith_iff`, `checkWith_iff` | Check a supplied tuple alone or together with escape and ordinary answers. |
| `synthesize_iff`, `checkLead_iff` | Find witnesses for a supplied matrix or check the entire leading candidate. Arbitrary read relations are allowed. Decidable equality suffices on symbols and private names. |
| `closed_criterion`, `fast_iff`, `find_iff` | If permissions include everything an allowed existential can observe, one MGU suffices. With a finite private name list, `find` tests closure and falls back to enumeration. |
| `projection_iff`, `checkTail_iff` | Trailing validity depends only on the public projection. The executable check uses a finite private name list. |
| `tail_transfer`, `tailOne_iff`, `tailOne_sound` | Reflexive trailing existence reduces to ordinary prefix existence on two blocks of slots. The transfer works for arbitrary families. One implication has an executable solver returning a solved matrix. |
| `leadOne_iff`, `answer_iff`, `answer_sound` | For one implication and `PublicClosed` reads, synthesize a matrix and the witnesses. This includes unrestricted and ground-only witnesses. |
| `leadOne_inputs`, `decideSupported` | The same matrix search is complete for **arbitrary** reads when the premise uses only retained universal inputs. This includes a true premise. |
| `top_check` | For a true premise, if the conclusion passes escape, checking the conclusion itself decides existence. |
| `jointSearch_iff` | Decide the stronger public problem `HasJoint` with arbitrary reads and premise. Some active point must be in the image of the successful substitution. The original moves giving this point need not be winning moves. |

The original `leadOne` and `tailOne` searches take a complete finite list of
constructors. Their tree enumerations can be very large. A successful
`leadOne` is sound for all reads. Its negative result needs a completeness
hypothesis from the table. No general decision claim is made for a
nonempty arbitrary premise with nonclosed reads.

## Several implications

[FamilySearch](FamilySearch.lean) decides `Family.Common`, which asks
for one public point activating every premise. Relevance is tested
separately on all rows. The policy must have closed public reads or
each premise must use only retained inputs. `Family.compatible_iff`
decides ordinary leading existence for arbitrary reads when the
premises are jointly satisfiable on retained inputs. The empty family
is allowed. [Pooled](Pooled.lean) combines the relevance paths of all
branches, following [Round 44](../../../jca/agent-collab/round-44-common-witness.md).

`Family.one_iff` gives the single-branch result for arbitrary ranked
signatures with decidable equality. Supply `Certificate.Packing`, a
nullary symbol and either a branching symbol or a proof that every
arity is at most one. The algorithm needs only the written constructors
and the packing symbols. [FamilyControls](FamilyControls.lean) runs the
solver on a signature of infinitely many constants.

## Required rows and maximality

[Extension](Extension.lean) treats [Round 42](../../../jca/agent-collab/round-42-maximal.md)
for arbitrary public permissions, uniform private permissions per
witness and all three escape rules. A nontrivial alphabet with explicit
packing suffices. Ordinary consistency may use different rows for
different premises.

* `Seed.present_iff` decides whether a specified public pattern has
  any admissible presentation. `Seed.examples_iff` tests a nonempty
  finite list of required ground rows.
* `Seed.all_maxima` computes every maximal extension of a tuple pattern.
  `Seed.extend` takes an equation system. `none` means an inconsistent
  seed. `Seed.successful` guarantees a nonempty list for every successful
  seed. The reported matrices themselves pass the tests.
* `Seed.stream_iff` enumerates the global maxima over any covering
  sequence of finite ground batches. `Seed.one_stage` and
  `Seed.antichain` exclude duplicates. [Batches](Batches.lean) builds
  the batches from an enumeration of the symbols, including countably
  infinite signatures. `Seed.semidecision` gives an effective positive
  test for general leading existence with enumerable symbols. Empty
  stages give no exhaustion criterion.

[Visible](Visible.lean) assigns private names to the visible holes of
the public MGU and freezes the others. The seed's leaf count bounds the
required number of names. [Seeds](Seeds.lean) enumerates cuts of ground
subtrees. It restores missing public occurrences when an atom needs
weak scope. [Budget](Budget.lean) sharpens the core size to n minus the
number of retained universals. Every private input and retained universal
needs a distinct surviving residual. The resulting finite searches
can grow quickly. [SeedControls](SeedControls.lean) tests a required
private read and maximization over incompatible premises.

## Proof routes

1. [Ground](Ground.lean) and [Core](Core.lean) prove `no_private` and
   `core`. On one branch, specialize private inputs at an ordinary
   consistency witness. For solved presentations, first delete private
   definitions. A unification run selects at most n original atoms with
   the same ordinary solutions. No read closure is needed for this step.
2. [Support](Support.lean), [Play](Play.lean) and [Plan](Plan.lean)
   compress this core at an active valuation. One path per name per
   side preserves exact support. To force a path, compare the term with
   its own ground instance. Projecting the MGU of each independent
   validity game preserves that game. This includes the separate
   validity tests for individual atoms. [Shallow](Shallow.lean) gives
   `shallow_iff` from [Round 31](../../../jca/agent-collab/round-31-leading.md).
3. [Swap](Swap.lean) and [Joint](Joint.lean) mark both the original game
   values and their substituted images. The same compression paths
   transport substitution across the two valuations. For an input-only
   premise, set the retained universals to their values in an active row.
   This supplies the required joint witness even when a witness reads
   an existential carrier but cannot see that carrier's inputs.
4. [Comparable](Comparable.lean), [Generate](Generate.lean) and
   [Tables](Tables.lean) prove the two-stage compression of
   [Round 37](../../../jca/agent-collab/round-37-comparable.md). At the
   first stage stop at the first marked descendant on each path.
   Reconstruct the compressed second-stage value from these frontier
   values. Each first-stage generator set still works.
5. [Certificate](Certificate.lean) proves `DAG.certificate` for closed
   public reads. Replay ordinary entailment at the second stage.
   [TopDAG](TopDAG.lean) proves `DAG.top_certificate` for arbitrary
   reads and a true premise. Here ordinary entailment is replayed at
   the first stage and the second stage supplies a generic play.
   `DAG.witness_certificate` bounds witnesses for a supplied public
   matrix. These are polynomial bounds on the numbers of shared nodes
   for bounded arity. They do not measure the runtime of the Lean search.

## Boundaries and comparisons

* `Separation.separation` proves the Round 19 example for every
  positive-arity constructor, including branching symbols, and for each
  escape rule. The negative result excludes all leading presentations.
* `Clauses.Layout.validity_iff`, `Clauses.reduction` and
  `Clauses.strict_reduction` encode CNF satisfiability with two universal
  inputs and only variable equalities. `Binary.validity` and
  `Binary.reduction` need a single forbidden read over one binary symbol
  and one constant. The strict variant has one universal. The reflexive
  variant puts the substituted key in the same universal block as the
  input. These are equivalences with CNF satisfiability. See
  [Round 32](../../../jca/agent-collab/round-32-carriers.md).
* [Round40](Round40.lean) identifies a distinction in the question at
  the end of [Round 40](../../../jca/agent-collab/round-40-reflexive.md).
  On its guarded instances `Ports.Round40.promotion` and
  `Ports.Round40.strong` permit designating **every** substituted port
  for combined or strong escape. A port lies at or after every universal.
  A designated key still needs its own definition, since its value
  is a compound observation of a tag that can vary through the guard.
  Thus the solved-case reduction with separate parameter sets transfers
  to equal sets, conditional on the paper's source reduction. The source
  hardness proof itself is outside these modules.
* `Ports.Difference.separation` shows why the same promotion does not
  establish the weak-only case. A four-position unary example has a
  weak answer with every port designated, no weak answer with only the
  key designated, and no strong answer even with the enlarged set.
* [Tracks](Tracks.md) gives a uniform reduction for all three rules.
  Forbid just the key's read of the tag. A single guarded implication
  can then express halting even when no variable is designated.
  Restoring the read admits the reverse query in the one-way rule example.

## Declaration map

All names below are in `JCA.Designated` unless qualified.

| Paper step | File and declarations |
| --- | --- |
| Expose the two observations | [Packing](Packing.lean) — `Forbidden.exposed`, `Forbidden.payload` |
| Escape-free converse | [Extract](Extract.lean) — `Forbidden.key_copies`, `Forbidden.extract` |
| Both comparisons | [Guarded](Guarded.lean) — `Forbidden.guarded_iff`, `Forbidden.open_read` |
| Shared marker, distinct ports | [Asks](Asks.lean) — `Tracks.shared`, `Tracks.two_ask` |
| Finite ranked requests | [TrackQuestions](TrackQuestions.lean) — `Tracks.observed_iff`, `Tracks.probe_pair`, `Tracks.unique_pair` |
| Enriched signature | [Enriched](Enriched.lean) — `Tracks.stageA` |
| Bottom-up decoding | [DecoderState](DecoderState.lean) — `Tracks.Binary.map_step`; [Decode](Decode.lean) — `Tracks.Binary.decode_term`, `Tracks.Binary.substitute` |
| Binary probes | [BinaryTracks](BinaryTracks.lean) — `Tracks.Binary.columns`, `Tracks.Binary.forces`, `Tracks.Binary.binary_iff` |
| Fixed source | [Source](Source.lean) — `JCA.Repeated.Rules.steps_path`, `JCA.Repeated.Indexed.Source.two_calls` |
| Branching signatures | [Boundary](Boundary.lean) — `Tracks.stageB`, `Tracks.Boundary`, `Tracks.boundary`, `Tracks.indexed`, `Tracks.universal`, `Tracks.halting` |
| Direction and restored read | [BoundaryControls](BoundaryControls.lean) — `Tracks.Example.restored`, `Tracks.Example.full` |

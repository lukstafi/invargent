# Several typings of one returned integer

A function takes a size and a depth. Its scheme also quantifies over
a key. The call passes no key at run time. If the call checks at keys
1 and 2, the result of that one evaluation satisfies both contracts.
Two calls need not return the same number.

## What the extra rule buys

Consider [staged_result_keys.gadt](../../../examples/staged_result_keys.gadt).
At each size n ≥ 6 the keys run from 1 through n, with 3 missing.
The return value r is either −5 or an integer in [1, n]. At key k it
also satisfies r ≠ k and r + 3 ≠ k. The recursive branch calls the
function once at the preceding depth and tests for 1 ≤ r ≤ n.

With any single key, n or n−1 can still pass that test.
[no_ordinary_definition](Original.lean) rules out the written recursive
scheme whenever the argument facts hold of size and depth.
[Staged.lean](Staged.lean) derives the same scheme with shared openings.
It uses the two rounds of [review 35](../../../jca/agent-collab/thesis-review-35.md#staged).
Start at 1. Check the key r + 3 clipped to [1, n]. Its postcondition
eliminates r = 3. Only then is r clipped to [1, n] an admissible key.
The second check leaves just −5.

[Run.lean](Run.lean) encodes both curried arguments and the two
pattern matches in the core. The outer test harness and printing
primitive are omitted. [RunTyping.lean](RunTyping.lean) checks the
recursive body under each instance of the scheme.
[Evaluate.lean](Evaluate.lean) proves safety and constructs a returning
evaluation at every depth on the [example heap](Heap.lean).
[staged_unique](Unique.lean) proves that every return on any heap
with the unique package constructor contains −5. The primitive contract
is vacuous when there are no external functions.

Now remove key 6 as well, allow only −5 and 3, and return 3 at zero
depth. This gives [circular_result_keys.gadt](../../../examples/circular_result_keys.gadt).
At r = 3 the two requests are for 6 and 3. [Circular.lean](Circular.lean)
shows that each admission succeeds given the other's proposed
postcondition. No legal trace can start. [reaches_reject](Failure.lean)
follows the program to the negative arm at every positive depth.
The safety theorem rules out both typings in the empty environment
with the trivial invariant. The evaluator can choose any matching arm.
This trace chooses the first arm when its guard holds.

## Why the rule is sound

* [Judgment](../Typing.lean) has two modes. `Typed` abbreviates the
  original one. The shared mode adds a let rule. The same right-hand
  side must check at every type of a nonempty family. Every pattern
  binding must be numeric. The continuation may use all the observations.
  [Typed.shared](../Program.lean) embeds each original derivation.
* [Matches.common](../Match.lean) applies the ordinary matching theorem
  once for each type. Matching fixes the list of names and addresses.
  A single heap address stores at most one integer. Hence the observations
  agree on the type of every bound variable. Other types lack this
  uniqueness property. The empty family would not even check the call.
* The [heap](../Heap.lean) carries the mode into the typing of closures.
  [Preservation](../Evaluation.lean) and [safety](../Safety.lean) cover
  shared openings in recursive bodies. [Views](Opening.lean) and
  [Derives](Safety.lean) give a narrower interface for a sequence of
  lets over ordinary right-hand sides. It works directly with the
  original heap and primitive contracts.
* [Family.opening](Family.lean) specializes the rule to a numeric payload
  and any tuple of public indices with an injective encoding. Private
  witnesses can differ. [Returns.lean](Returns.lean) proves the typing
  premise of [paired](../../../jca/agent-collab/thesis-review-33.lean)
  and [all_probes](../../../jca/agent-collab/thesis-review-39.lean)
  for one evaluation. [License.lean](License.lean) uses
  [licensed](../../../jca/agent-collab/thesis-review-35.lean) for
  proposals that become admissible in stages.

## An exact safety test for a fixed client

The [client](Packet.lean) calls a service on zero. It unpacks the
integer z, checks both inequalities for z = 0, and returns z. Write
A(k) for admission and P(k,z) for the return contract.

| Property | Equivalent condition |
| --- | --- |
| Original typing at Integer 0 | ∃k. A(k) ∧ ∀z. P(k,z) → z = 0 |
| Safety for every conforming implementation | ∀z. ∃k. A(k) ∧ (P(k,z) → z = 0) |

[Intersection.lean](Intersection.lean) proves the second condition
sufficient. All admitted typings can be fixed before the call.
A key selected using z merely points to the contract that excludes a
hypothetical bad answer. [Countermodel.lean](Countermodel.lean)
constructs a primitive returning any nonzero answer compatible with
all contracts. With no admitted key the call itself fails.
[Exact.lean](Exact.lean) proves necessity and equivalence to the
restricted shared rule.

If the payload sets are integer intervals and have a common possible
answer, [two](Intervals.lean) reduces safety to two instances, one
excluding −1 and the other excluding 1. [Limits.lean](Limits.lean)
shows both the sharpness and the role of the hypotheses. The segments
between 0 and a nonzero k require two instances. The sets {0} ∪ [k, ∞)
for k ≥ 1 require infinitely many. The intervals [k, ∞) alone also
require infinitely many and have no common possible answer.

[Check.lean](Check.lean) checks an explicit key expression.
[Decision.lean](Decision.lean) decides both conditions for the
[integer fragment](../Linear/README.md), including min and max.
Run the [examples](Examples.lean) from the repository root.

```sh
cd lean
lake build InvarGenT.Shared.Examples
lake env lean --stdin <<'LEAN'
import InvarGenT.Shared.Examples
open InvarGenT.Runtime.Shared.ContractSpec InvarGenT.Linear.Presburger
#eval [verify 0 segment.single, verify 0 segment.shared,
       verify 0 ray.single, verify 0 ray.shared]
LEAN
```

The result is `[false, true, false, true]`. These are decisions for the
specified client and service contracts. The development leaves open
which programs rejected by the OCaml checker admit shared derivations.

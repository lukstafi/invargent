# Metered reduction with at most one unary symbol

Import `JCA.BitRun`. The names below live in `JCA.BitRun` unless qualified.
The same prefix instance has three executable entry points. Each returns
a pair of the computed result and its operation count.

| Entry point | Result | Main theorems |
| --- | --- | --- |
| `execute` | 3-CNF over natural numbers | [`reduction`, `within`, `certificate`](SAT.lean) |
| `singleExecute` | one system of word equations with a finite variable type | [`single_reduction`, `single_tiny`](Single.lean) |
| `verify` | Boolean judgment on a supplied list of bits | [`verified`, `verification_work`, `sound`](Certificate.lean) |

Take a monadic signature with a ground tree and two distinct symbols
(`Alphabet rank`). Assume `Subsingleton (Letter rank)`. This permits
either zero or one unary symbol. Supply lists covering all symbols and
all family indices, decidable equality on both types, the two constraint
families and a decidable prefix predicate `U` on `Fin n`. With `U` always
false, use `plain_reduction`, `single_plain` and `plain_verified` for
ordinary answers.

A satisfying assignment of the 3-CNF exists exactly when the family
has a prefix answer. The word output has the same property. It uses only
the supplied target letter `a`. A unary symbol in the source can serve as
`a`. When the source has none, choose a separate target such as `Unit`.
Whenever the word output is solvable, it has a solution assigning at most
two letters to every variable. This bound applies to the Boolean encoding
in the output system. Expanded source answers can be much larger.

## Bounds and proof route

Let `l = Direct.size alphabet is D C`. This counts the two variable ranges,
alphabet entries, family indices, written nodes and equations. See
[the size definition](../Direct/Size.lean). Each work bound is at most
its value at 1 times `(l+1)^10`. Output sizes use `(l+1)^5`.

| Computation | Work bound | Output bound |
| --- | --- | --- |
| 3-CNF reduction | `total l` | `Direct.satBound 1 * (l+1)^5` clauses |
| Reduction to one word system | `singleBudget l` | `Direct.singleBound 1 * (l+1)^5` cells |
| Compilation and certificate checking | `verifyBudget l` | `3 * Direct.satBound 1 * (l+1)^5` bits suffice |

1. [`Front.prepareRun`](../Front/Prepare.lean) computes Boolean clauses,
   conditional copies and plain word equations. [`compile`](Compile.lean)
   consumes those fields. The theorem `compiled` also works independently
   for arbitrary inputs with `Unary.Links.Simple` guards. Each guarded
   side is empty or a single variable. The reference compiler and the
   small-solution argument are in [Unary](../Unary/README.md).
2. [`Emit.build`](Build.lean) scans the plain equations to choose the width
   `W = 2*n+1` for `n` plain tokens. It builds the clause list directly on
   a tail. [Gate templates](Templates.lean), [adders](Words.lean) and
   [selectors](Selectors.lean) cost at most `50*k` ticks together with
   the scan for `k` output clauses. A full adder uses five truth tables of
   four clauses each. The digit of a constant letter is true only at bit
   zero, so a single index test suffices.
3. [`number`](Number.lean) records all three literal names per clause.
   A lookup scans to the first equal name. [`nodeEq`](Comparison.lean)
   charges for inspecting arithmetic word suffixes and Boolean clause
   suffixes. Each pool entry weighs one plus its suffix length, or one
   if it carries no suffix. For total weight `p`, a lookup costs at most
   `18*p+1` ticks. Every output identifier is below `3*k`.
4. [`build_payload`](Arithmetic.lean) bounds the weight of the entire
   pool by `size cs gs es`. Its [Boolean contribution](Payload.lean)
   uses the sum of `(length+1)^2` over input clauses. A long clause may
   contribute many long suffixes. [`short_topology`](Widths.lean)
   bounds each reachability clause by four literals. Only the separate
   tip choices need a growing width bound. [`limit_degree`](Degree.lean)
   then gives degree five for the pool. The scan-based compiler takes at
   most `64*(size cs gs es + 1)^2` ticks. Composing with preparation
   gives degree ten.
5. [`Word.compile`](WordOutput.lean) adds three sign rows and a slack row
   per clause. It gathers variable occurrences, measures the pool and
   [compares names](WordNames.lean) to assign finite indices. It takes
   at most `2500*(k+1)^2` ticks. Each clause contributes 10 variable
   slots, 4 equations and 14 tokens, or 28 cells in total. Duplicate
   names refer to their first slots.
6. [`Check.verify`](Verifier.lean) takes at most `37*k+8` ticks for
   every supplied list. It checks for exactly `3*k` bits before loading
   the array. An oversized list requires inspecting only one extra cell.
   A passing list gives a valid source answer via `Direct.fromBits`.
   The work theorem covers building and checking the formula. Searching
   for a certificate and expanding the answer are outside that bound.

## What a tick measures

[`DAG.Work`](../DAG/Meter.lean) records a result, a count and proofs of
agreement with a reference expression and an upper bound. The meter
counts list visits, tests, branches and fixed construction steps. It
treats scalar arithmetic, array access, reads from the supplied input
and equality on input identifiers as unit operations. Suffixes can be
shared by reference. Structural comparisons pay for traversing them.
The metered numbering algorithm uses no hash-table assumption.

Strict evaluation can introduce extra work when an implicit argument
contains a reference list or a size expression. In Lean 4.19, inspecting
the generated C exposed calls to `Unary.CNF.emitWord` alongside metered
emission and a redundant `Direct.size` traversal. [`Delayed`](Templates.lean)
now suspends both indices of a tail builder, and the final wrappers inline.
Spot checks of the generated entry points after this change found the
reference calls confined to suspended specification functions. Inlining
the mismatched-tag branch also keeps the suffix-length bounds out of
comparisons. [check_ir.py](check_ir.py) tests selected direct calls and
the verifier array conversion. It does not follow indirect calls through
closures. A suspended specification may itself mention the larger
computation.
The proofs concern the stated operation model. They give no bound on
generated instructions, allocation, stack use, bit complexity or elapsed
time.

## Replay

From `lean/`, run

```sh
lake build JCA.BitRun
python3 -B JCA/BitRun/check_ir.py
lake env lean --stdin <<'LEAN'
import JCA.BitRun
open JCA.BitRun JCA.BitRun.Controls
#eval (prefixSearch.result, prefixSearch.ticks)
#eval counts true
#eval counts false
#eval casesRun
#eval NoLetters.counts
#eval Copy.counts true
#eval Copy.counts false
#print axioms reduction
#print axioms single_reduction
#print axioms verified
LEAN
```

[Controls](Controls.lean) first compares two suffixes that agree on the
head but differ on the second literal. The first match has index 1 and
costs 15 ticks. The next two rows have the following fields.

| Goal | Clauses | SAT ticks | Slots | Equations | Cells | Total word ticks |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `k = k` | 22 | 4066 | 220 | 88 | 616 | 82823 |
| `k = g(k)` | 88 | 88069 | 880 | 352 | 2464 | 1944168 |

The positive example accepts a 66-bit table in 4888 ticks. Flipping its
first bit, dropping that bit and appending 10000 extra bits all fail.
[`NoLetters`](NoLetters.lean) proves that two distinct constants cannot
be equal and reports `(52, 22772, 520, 1456, 490238)`, omitting the
equation count.

[`Copy`](Copy.lean) fixes a word to one letter. One flag setting copies
it to another variable. The other requires it to be empty and makes the
system unsatisfiable. Both runs emit 242 clauses in 774579 ticks. Checking
the 726-bit fixtures takes 8962 ticks each. The table construction here
supplies test data separately from the measured checker.

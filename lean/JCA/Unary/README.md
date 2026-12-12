# Word equations over at most one letter

In the system `xx = yg`, `ggg = y`, the second equation sets `y` to
three copies of `g`. The first then sets `x` to two copies. With just
`xx = g`, the same arithmetic would require half a letter.

[Solver.lean](Solver.lean) decides such systems and constructs a
substitution. [Bound.lean](Bound.lean) proves a small-solution theorem
by rounding. [Links.lean](Links.lean) uses it to compile the Boolean
choices in the monadic reduction to a single ordinary word system.

## Replay

From the repository root, run

```sh
cd lean
lake build JCA.Unary
lake env lean --stdin <<'LEAN'
import JCA.Unary
open JCA.Unary JCA.Unary.Examples
example : Sat unique := by decide
example : ¬ Sat half := by decide
#eval recover unique
#eval (solve half).isSome
#eval Bits.produce unique
#eval Bits.check unique (true :: answer.tail)
#eval (Guarded.compile (choose true) copies fixedRow).length
#eval (Links.compile (choose true) copies fixedRow).length
#eval CNF.check onlyFlag table
#eval CNF.check onlyFlag table.tail
#print axioms Small.short_words
#print axioms Links.numbered_iff
LEAN
```

The first two evaluations return `some ([(), ()], [(), (), ()])` and
`false`. The next two produce a 16-bit certificate and reject a bit
change. The two compilers give 1184 and 242 clauses for the same
conditional copy. The last two evaluations accept a table for a
one-selector formula and reject its truncation.

[Examples.lean](Examples.lean), [Replay.lean](Replay.lean),
[GuardExamples.lean](GuardExamples.lean) and
[LinkExamples.lean](LinkExamples.lean) also check these cases in Lean.
The names below are relative to `JCA.Unary`.

## From words to lengths

A word expression is a list over `A ⊕ X`. A left injection is a letter
and a right injection is an unknown. A system is a list of pairs of
expressions. [Lengths.lean](Lengths.lean) gives their meaning by
substitution and concatenation. These types and semantics agree by
definition with [JCA.Words](../Words/System.lean).

Over a subsingleton alphabet, equal lengths imply equal words. When a
literal occurs, its letter supplies every word of any prescribed length.
When there is no literal, assigning the empty word everywhere solves
the system, even if the alphabet is empty. Two distinct letters already
break the converse from lengths to words, as `Examples.boundary` shows.

[Translate.lean](Translate.lean) gives each occurring unknown a coordinate
and requires its integer value to be nonnegative. The solver uses the
[Presburger model search](../../InvarGenT/Linear/Presburger.lean).
It needs decidable equality on unknowns and no enumeration of their type.
Opening `JCA.Unary` enables `decideSat`, a scoped instance for
`Decidable (Sat s)`.

| Result | Guarantee |
| --- | --- |
| `solve_iff` | The solver returns a substitution exactly when the system has one. |
| `sound`, `none_iff` | A returned substitution solves every equation. Failure proves unsatisfiability. |
| `Bits.exact` | A solution exists exactly when a binary certificate of at most N² bits passes the checker. |
| `Bits.produce_iff`, `Bits.verified` | Bounded model search produces a certificate exactly on satisfiable inputs. Every returned certificate passes. |

Here N counts all letter and unknown occurrences on both sides. A
[certificate](Certificate.lean) gives N little-endian bits for each
distinct unknown in the order returned by `support`. The checker reads
the lengths without constructing the expanded words.

## Why N bits suffice for each unknown

For a row of width w, count both sides. Let V be the product of w+1
over all rows, with empty product 1. The theorem `Small.short_words`
bounds each length strictly below V. The inequality w+1 ≤ 2ʷ gives
V ≤ 2ᴺ.

Take a balanced assignment l minimizing the sum of the lengths of all
written sides after substitution. Fix an occurring unknown x of positive
length M. At each integer t from 0 through M, replace l(y) by
⌊t · l(y) / M⌋. Leave letters in place. Each unknown occurrence contributes
a rounding error in (−1, 0] relative to the scaled length. Each letter
contributes an error in [0, 1].

For a row u = v, start with the rounded length of u minus that of v.
Add the number of unknown occurrences in u and the number of letters
in v. [Rounding.lean](Rounding.lean) and [Residual.lean](Residual.lean)
show that the resulting digit lies between 0 and w. Encode all rows
together in mixed radix. The code has V possible values.

If two times gave the same code, the rounded assignment at the later
time would exceed the earlier one by a nonnegative vector that preserves
every equation when subtracted from l. Its x coordinate is the difference
between the times. [Collision.lean](Collision.lean) shows that subtraction
would strictly reduce the minimum. Thus the M+1 codes are distinct, and
M < V. Unused coordinates may be set to zero.

[Doubling.lean](Doubling.lean) tests the scale of the bound. The chain
x₀ = g, xᵢ₊₁ = xᵢxᵢ has 3n+2 symbols and forces length 2ⁿ at xₙ.
Writing a separate binary numeral for every length costs at least
(n+1)(n+2)/2 bits, even with variable widths. The lower bound applies to
independent numerals. The chain itself reuses each preceding word twice.

## From guarded systems to one ordinary system

[GuardSyntax.lean](../Words/GuardSyntax.lean) adds Boolean clauses
`cs` and conditional equations `gs` to the plain equations `es`. Each
conditional equation has one signed Boolean selector. Its equality
must hold whenever the selector is true.

* [Guarded.lean](Guarded.lean) accepts arbitrary conditional equations.
  It builds a single 3-CNF formula. The adders run on both sides of
  every equation. A selector controls only the final bit comparisons.
* [Links.lean](Links.lean) specializes the conditional equations to
  copies and empty words. Its semantic theorems require `Links.Simple gs`,
  meaning that each conditional side is empty or a single unknown.
  The compiler compares these inputs directly.
* [Compile.lean](Compile.lean) handles ordinary systems without selectors.

For the general construction fix a satisfying selector assignment and
apply the small-solution theorem to the enabled rows together with the
plain rows. All input symbols together bound their size. The compiler
never has to enumerate selector assignments.

For links, even the number of conditional rows drops out of the bit
width. [Collapse.lean](Collapse.lean) replaces every unknown in the
plain equations by its length in one solution, used as a new variable
name. Occurrences of unknowns of length zero disappear. Obtain a small
solution of the resulting system and give equal old lengths equal new
lengths. Keep zero fixed. This preserves all enabled links and proves
`Links.short_words` with the same Boolean assignment.

### Exact size

Let L count literals in the Boolean clauses, C count those clauses
and m count all equations. In the general construction n counts symbols
in all equations. In the specialized construction n counts only plain
symbols. With W = 2n+1, both compilers emit

```text
K = 4L + 2C + 2 + (20W + 2)n + 2Wm
```

three-literal clauses. For plain systems take L = C = 0.
[Arithmetic.lean](Arithmetic.lean) verifies the carry recurrence.
[Gates.lean](Gates.lean) gives twenty clauses per full adder. Both
end carries are pinned to zero, which rules out equality by wraparound.
[Assignment.lean](Assignment.lean) proves that a small solution fits
at every intermediate sum. [GuardCounts.lean](GuardCounts.lean) gives
the uniform bound 44t² + 30t + 2 whenever L, C, n and m are each at most t.

The following theorems have versions in both `Guarded` and `Links`.

| Result | Guarantee |
| --- | --- |
| `compile_iff`, `compile_size`, `compile_bound` | Equivalent 3-CNF with K clauses and numeric identifiers below 3K. |
| `check_iff`, `check_sound` | A 3K-bit truth table suffices. A passing table yields words and selectors. |
| `reduce_iff` | Composing with the [3-SAT reduction](../Words/ThreeSAT.lean) yields one equivalent word system over any target alphabet with a supplied letter. |
| `numbered_iff`, `numbered_size` | After [numbering](../Words/Number.lean), the system has a name space of size 10K, 4K equations and 14K symbol occurrences. |
| `tiny_iff`, `readWords_ok` | Every satisfiable output admits words of length at most two. Any solution of the numbered system yields a solution of the original guarded instance. |

These bounds count the written outputs. They do not bound solver time.
[Index.lean](Index.lean) proves that executable hash-table numbering
returns the exact first-occurrence positions specified by list search.
Lean uses this equality when compiling the three functions named
`compile`. Hash collisions leave the results unchanged.

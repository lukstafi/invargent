# One implication with a fixed number of linear examples

[Round 36](../../../jca/agent-collab/round-36-linear-examples.md) lets
the number of examples grow with the input. Its ordinary lower bound
uses one example per bit of an input name. Here the signature consists
of q constants and the solver handles one ordinary implication D ⇒ C.
For fixed q and sample count m, decision takes polynomial work.
The algorithm also constructs an answer.

The specification is [`JCA.LinearExamples.Plain`](../LinearExamples/Question.lean).
An answer presents a relation by equations and existential projection.
Some tuple in that relation must satisfy D. All tuples in the relation
that satisfy D must satisfy C. Each example must have a completion in
the relation. These witnesses may differ. Within one linear example
each blank occurs at most once across all coordinates.

## Statements and entry points

All names below are in `JCA.FixedSamples`. The ground algebra must be
inhabited. Singleton signatures are allowed. The solver receives complete,
duplicate-free lists of the coordinates and symbols as `Programs.Roster`
values. For `Fin n` use `LinearExamples.coords n`.

* [`solve_iff`](Solve.lean) proves that `solve` decides `Plain` given
  linearity. [`tractable`](Quartic.lean) proves the same equivalence
  for `execute`, which also counts work. With
  L = 1 + |X| + |D| + |C|, the bound is
  `Meter.budget 1 1 1 q m * L^4`. Here |X| counts public coordinates
  and |D| and |C| count equations.
* [`guarded`](Guard.lean) checks the linearity condition first and
  returns `none` for a repeated blank. [`guard_quartic`](GuardCost.lean)
  includes the guard in the quartic estimate.
* [`synthesize_spec`](Synthesis.lean) distinguishes a nonlinear example,
  a negative answer and success. [`run_sound`, `run_iff` and
  `synthesis_bound`](Quintic.lean) cover the metered version. It returns
  one equation per coordinate on success and uses at most
  `Meter.synthesisCost 1 1 1 q m * L^5` ticks.

## From valuations to columns

Choose an active tuple and one completion per example. Read down each
coordinate. Its **column** is a word of length m+1 over the constants.
The active value occupies the low position, followed by the sample
values. A constant symbol gets its diagonal column, with the same entry
in every position.

[`map_projects`](Columns.lean) proves a closure property. Apply the
same function on columns to every coordinate, requiring only that it
fix diagonal columns. The new tuple still belongs to the answer.
The proof applies the function to private coordinates too.
[`body_exact` and `least`](Generate.lean) give the converse construction.
Keep each diagonal column constant and give each other column its own
parameter. The resulting equations present the least relation containing
the chosen tuples among all presentations by equations.

[`plain_iff`](Feasible.lean) reduces answer existence to choosing
columns. Each example pin restricts just one position of one column.
Linearity allows these tests to be independent. The low values must agree
on D. Every operation fixing diagonal columns that makes D true must
also make C true.

## The dynamic program

There are p = q^(m+1) possible columns. The solver avoids enumerating
the p^|X| assignments to public coordinates.

1. [Partition](Partition.lean) all points, including one point per
   constant, by equality in D and by equality in D ∪ C. Call the first
   classes fine and the second joint. Each fine class lies in one joint
   class.
2. [Within each fine class](Blocks.lean), collect the possible sets of
   columns. Each point contributes one permitted column. After each step,
   [remove duplicate rows](Gather.lean). Mark every pair of columns
   present together.
3. Within a joint class, union the sets of columns and the marked
   fine pairs. Mark all pairs of columns present in the joint class.
   At the outer level retain the two sets of pairs.
   [`tables_iff`](Assemble.lean) proves the independent choices can
   be assembled into a single global assignment.
4. [Read the pairs](Pairs.lean) as two graphs on the palette. Require
   equal low values on every fine edge. For two or more constants the
   joint endpoints must be connected by fine edges. If two components
   have equal low value but are distinct, at least one is disconnected
   from the diagonal column for that value. Changing only that component
   separates them while fixing constants. This is the key step of
   [`check_iff`](Closure.lean).

[`widths`](Width.lean) bounds the three table sizes by 2^p, 2^(p+p²)
and 2^(2p²). These bounds are independent of the number of input points.
They are large. The implementation builds just the rows reached by the
folds. [`reconstruct`](Restrict.lean) fixes one more point at a time and
repeats the decision test to select a column that preserves feasibility.

## How many samples distinguish inputs?

Suppose a required all-a tuple satisfies D. It can serve as the active
tuple [even if other examples are nonlinear](Anchor.lean).
Assume a solution exists and every solution lets each of t designated
coordinates differ from a and lets each pair of them differ from one
another. The witnessing tuples may depend on the coordinate or pair.
[`sample_lower`](Counting.lean) proves

    t + 1 ≤ q^m

for m **additional** examples. All low entries agree. Two designated
coordinates with identical remaining words would be forced equal in the
least relation. The all-a word would force that coordinate to be constant.
This reserves one word and requires t more.

[`exact_count`](Sharp.lean) proves sharpness. For t public coordinates
and empty D and C, [assign a different non-all-a word](Code.lean) to
each coordinate. Each position gives a complete ground example. With
two constants, two additional examples distinguish three varying inputs.

## Replay

From the Lean project directory, run

```sh
lake build JCA.FixedSamples
lake env lean --stdin <<'LEAN'
import JCA.FixedSamples
open JCA.FixedSamples JCA.FixedSamples.Examples JCA.LinearExamples
#eval execute symbols variables [] equal [left,right]
#eval report [left,right] [] equal
#eval report [both] [] equal
#eval report [both] equal []
#eval report [shared] [] colors
#eval execute symbols (coords 3) premise goal [abc]
#eval execute symbols (coords 3) premise goal [bac]
#eval execute symbols (coords 3) premise goal [abc,bac]
#eval (words symbols 2 false).map (fun code => List.ofFn code)
LEAN
```

* The first two queries ask for x = y with examples (0, _) and (_, 1).
  Decision returns `(true, 165040)`. Synthesis returns two equations in
  412439 ticks. [`returns_copy`](Copy.lean) proves their projection is
  exactly equality. The samples reuse the same blank name independently.
* [The pinned tuple](Examples.lean) (0, 1) violates an unconditional
  equality. It can coexist with equality as a premise. A repeated blank
  in the same tuple gives `nonlinear` before solving.
* [The last three decisions](Controls.lean) ask for x = y ⇒ y = z.
  Both (0, 1, 0) and (1, 0, 0) work separately, each in 49187 ticks.
  Together they fail in 205698 ticks. Their coordinatewise disjunction
  gives (1, 1, 0), which activates D and violates C.
* The final line prints the three available nonzero two-bit codes.

## Cost model and scope

The [meter](../DAG/Meter.lean) counts list visits, elementary tests and
table operations. It includes [partition construction and lookup](Prepare.lean),
[column enumeration](PaletteRun.lean), [sample access](InputRun.lean),
[products and elementwise duplicate checks](Advance.lean), [nested
folds](Rounds.lean), [palette closure](CheckRun.lean) and [answer
reconstruction](SynthesisRun.lean). A coordinate or blank comparison,
one coordinate read from a supplied sample, and a comparison of two fixed
palette elements are primitive operations. This is a source-level bound.
It assumes the finite rosters and sample functions have been supplied.

The coefficient grows with q and m. The result does not establish a
polynomial bound when those vary, or for a quantified prefix, nonconstant
symbols or several ordinary implications.

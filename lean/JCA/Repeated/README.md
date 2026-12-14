# One repeated blank and one implication

Run `lake build JCA.Repeated` from the Lean directory. All names below
are in `JCA.Repeated`. The main statements concern the projected
equation systems in [LinearExamples.Question](../LinearExamples/Question.lean).

[Universal.one](One.lean) gives a fixed prefix, a fixed premise equation
and a fixed partial example. A two-counter program and its initial
configuration determine one conclusion equation. The question has an
answer exactly when that program terminates from that configuration.
Distinct inputs produce distinct equations.

[TapeMachine.language](Languages.lean) takes any language recognized by
a Turing machine on binary words. It fixes the prefix, premise and sample
for that language. The one conclusion equation encodes the word
injectively and has linear size. In both results, only **one ground
subterm** of that equation varies.

Take any [padding](../Branching/Padding.lean) with a nullary symbol and
a symbol of arity at least two. The variables occur in this order.

| Quantifier | Variables | Entries in the one example |
| --- | --- | --- |
| existential | six data terms | six independent blanks |
| existential | saved result z | blank b |
| universal | p inputs | fixed ground terms R |
| existential | output y | the same blank b |

[Counts](Counts.lean) counts variable occurrences in the written tuple.
One blank occurs twice and every other blank occurs once. The example
fixes no data values. Splitting b into two independent blanks makes
every instance in this family positive, even on a program that loops.
[Split](Split.lean) proves this directly from prefix validity and a
constant output strategy.

## Main results

| Theorem | What it establishes |
| --- | --- |
| [Universal.fixed](Universal.lean) | One template serves every CM2 program and configuration. Only its conclusion depends on the input. |
| [Universal.boundary](Boundary.lean) | The same template gives the example question and two versions of quantified JCA. The varying equation has linear written size. |
| [Universal.solvers](Boundary.lean) | On finite alphabets with decidable equality, unrestricted search succeeds at some stage iff the machine terminates. The bounded solver always succeeds on the split example. |
| [Universal.source](Source.lean) | One fixed directed ground rewrite table suffices, with six unknowns, a varying start term and a fixed goal term. |
| [Universal.pinned](Pinned.lean) | Five fixed simultaneous rigid equations have three variables. Pinning one variable to an injective code of the input gives the same termination test. |
| [Universal.ordinary](UniversalPlain.lean) | Without a prefix, two ordinary implications each have one premise equation and one conclusion equation. Three of those equations are fixed. |
| [Universal.fixed_plain](UniversalPlain.lean) | Without a prefix, one ordinary implication and one fixed partial example suffice. This construction allows unrestricted sharing of blanks. |
| [Universal.plain_lower](Diagonal.lean) | The ordinary and partial-example tests carry the diagonal lower bound too. |

The quantified versions are [Template.Top and Template.Two](Template.lean).
In the first, the second implication has premise `inputs = R ∧ y = z`
and empty conclusion. In the second it has premise `inputs = R` and
conclusion `y = z`. The first version asks only for a witness. The second
requires the equality at every active assignment. [Branches](Branches.lean)
proves both equivalences.

## The single varying position

[Universal.single and TapeMachine.site](LiteralSite.lean) locate one
position in a fixed term. [Single](Single.lean) records a premise,
sample inputs, position and function mapping a source input to a ground
tree. In the conclusion, the left side is always the output variable.
[Position.put](Position.lean) inserts the tree at the specified position
on the right side. Every fork above that position has a fixed sibling.
The inserted tree determines the source input and has linear size.

[TapeMachine.online](Online.lean) shows that two fixed contexts suffice
to write the tree for a binary word. Start with a fixed tree. Read the
bits from left to right. At each bit, use the corresponding context to
enclose the current tree once. A final context wraps the result. The
exact node count is the size for the empty word plus one positive cost
for each bit, determined by that bit alone. [Writer](Writer.lean) gives
the fold and cost proof. [Stream](Stream.lean) derives the contexts from
the encoding. Their existence is proved for each fixed machine.

[Single.outcomes](Outcome.lean) compares the two searches on the resulting
singleton equation lists. The unbounded search finds an answer exactly on
accepted inputs. The bounded solver succeeds on every split sample.

## Turing machines and the scope of undecidability

[Window](Window.lean) simulates an arbitrary finite-state machine
with a [two-way tape](../Turing/Machine.lean). Two lists represent
the written part of the tape. Both continue with implicit blanks.
A missing instruction ends the computation. The simulation drains the
lists to a fixed final configuration. It gives a directed rewrite table
and fixed equation templates for every machine in [Turing](Turing.lean).

[TapeMachine.veanes](Veanes.lean) proves the pinned system assertion of
[`thm:veanes`](../../../jca/paper/sections/two.tex) for acceptance by halting.
The state and alphabet types have finite covers and decidable equality.
There are five rigid equations with ground hypotheses over one binary
constructor and finitely many constants. The three variables have type
`Option Bool`. Pinning `none` to the code of a word w leaves a solution
exactly when the machine halts on w. The code is injective and its size
is exactly `11 + 2 * w.length`.

[Undecidable](Undecidable.lean) uses the [binary program
encoding](../Turing/README.md). The question decodes its input, rejects
malformed programs and constructs the sample and equations for the
decoded machine on that same word. Here the machine varies, so its
template may vary too. The question on the resulting equations has the
following exact form.

```lean
Prefix (U 6 q.p) [q.premise] [q.conclusion] [sample 6 q.inputs]
```

* `TapeMachine.query_iff` identifies this question with self-halting.
  `automatic` proves the version with independent blanks for every input.
* `TapeMachine.undecidable` excludes a Turing decider on binary words.
  `no_decider` already excludes one on valid program codes.
  `no_rejection` excludes recognition of the negative language.
  [`no_failure_test`](Outcome.lean) likewise excludes a recognizer
  for failure at every search stage on finite target signatures with
  decidable equality.
* [Bare](Bare.lean) obtains the decision lower bound for two ordinary
  implications, including the variant with an empty second conclusion.
  [Samples](Samples.lean) derives the same bound for one ordinary
  implication and one partial example with unrestricted sharing.
  Computing this example uses decidable equality on target symbols.

These diagonal results concern the composition of preprocessing and
solving. A result about an independently chosen serialization of arbitrary
target instances would also need a machine implementation of the
translation or a closure theorem. See [pipeline](../Turing/Diagonal.lean).

## One template for all two-counter programs

[CM2](CM2.lean) implements Definition 2 and Problem 5 of
[Dudenhefner, FSCD 2022](https://doi.org/10.4230/LIPIcs.FSCD.2022.16).
Code addresses start at zero. A successful decrement jumps, an empty
counter falls through, and leaving the program halts. The reduction
takes **both** the instruction list and the starting configuration as
input. No external fixed universal machine is a hypothesis.

[Numbering](Numbering.lean) numbers instruction lists and proves the
decoder round trip. [Diagonal](Diagonal.lean) proves two statements
about each fixed family. Its positive slices include every set
recognized by termination of a CM2 program on counters n and 0. No CM2
program recognizes its negative diagonal on that same convention.
The contradiction comes from running the purported recognizer on its
own number. [Semi](Semi.lean) gives an executable stage search and
proves its soundness and completeness for arbitrary finite lists of
partial examples, including shared blanks, on finite nontrivial
alphabets with decidable equality. The plain variant uses public
coordinates numbered by a finite ordinal.

[Measure](Measure.lean) counts two symbols per instruction plus one
symbol per unit of each jump address. It adds the initial address and
the two counter values. [Linear](Linear.lean) gives upper and lower
linear bounds on the written prefix conclusion in this unary measure.
The ground code in [Literal](Literal.lean) has exactly 11 plus twice
this length in nodes. [ReadInput](ReadInput.lean) shows why equally
long inputs cannot collide. Evaluating the right side of the conclusion
at a fixed valuation recovers the full initial tree.

The size bounds count written nodes. The direct universal construction
enumerates every possible five-stack observation and all pairs of
parser states. Its fixed constants are enormous. The builds check the
general proofs without materializing that table.

## Proof route

### From CM2 to a fixed tree problem

[Interpreter](Interpreter.lean) stores the program on two stacks with
the cursor between them. The next two stacks hold the counters. The
fifth counts instructions to skip. [Tape](Tape.lean) proves that seeking
lands at the intended address. [Jump](Jump.lean) follows a successful
decrement through reading its destination, rewinding and seeking.
[Termination](Termination.lean) proves both directions. Every simulated
instruction uses at least one interpreter step, so a finite interpreter
run cannot hide an infinite source run.

[StackWrite](StackWrite.lean) records each interpreter step in a tree.
Its five stack tails are common to the two sides. The differing heads
are determined by the finite control and its observations.
[StackRead](StackRead.lean) proves that the bottom-up check recognizes
enough structure to recover a run. The first projection of a history
lists the old configurations and appends the fixed final one. The
second lists the new configurations. Prepending the input to the second
projection must yield the first. This is [Diagram.Shift](Grammar.lean).

### Directed rewriting and the repeated sample

[Agreement](Agreement.lean) puts three copies of the history in a single
ground rewrite system. Two copies have different projections. The third
allows a separate comparison with each. Pairwise intersections of the
reachable leaf colors force each comparison to use the intended rules.
[Shift](Shift.lean) combines nine checks into one pair of terms using
six data variables. The design follows the shifted-history method in
[Ganzinger, Jacquemard and Veanes, §3](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/98ASIAN.pdf).

[Rules](Rules.lean) and [Reach](Reach.lean) allow any finite directed
ground rule table. Each of k rules has two columns, and one final column
supplies the tail. [Forward](Forward.lean) turns a path into a body for
two calls. [Counter](Counter.lean) and [Reverse](Reverse.lean) handle
arbitrary binary bodies by counting heads that cannot reach the goal.
The count cannot decrease from the first call to the second. The first
call contains the entire second result as its tail. Its extra head must
therefore reach the goal. The count uses classical logic in the proof.
The translation has no test for reachability.

[Request.prefix_iff](Prefix.lean) recovers the two evaluations from
the prefix and example by freezing all parameters except the universal
inputs at the example witness. [Rules.reduction](Reduction.lean)
composes the equivalences through the actual one-constant binary syntax
and [padding](Request.lean). It also exposes the reduction for another
fixed rewrite source via `Rules.fixed_reduction`.

### Symmetric equations and the ordinary branches

[Parameter](Parameter.lean) and [SREU](SREU.lean) give a second route
from the same history. Two congruences constrain the alphabets of the
move and configuration trees. A third checks the move tree. Two more
compare projections. [Ordinary](Ordinary.lean) composes these equations
with [Chains](../Chains/README.md) and [Branching](../Branching/README.md).
[Slots](Slots.lean) and [Change](Change.lean) keep the public names
fixed while varying just the left sides of source goals.
[Stable](Stable.lean) keeps the literal in the first conclusion.
[Plain](Plain.lean) converts the fixed witness equation into a tuple
of patterns by unification.

## Smaller constructions and controls

[CM2Reduction](CM2Reduction.lean) builds a separate, smaller template
for each fixed program. [Growth](Growth.lean) proves exact positive
affine growth when varying its first counter. [Checks](Checks.lean)
rejects the reverse of a directed rule. [Parity](Parity.lean) accepts
all even inputs and rejects all odd ones under the same sample.
[Controls](Controls.lean) runs the interpreter on both jumping and
looping examples and proves the exact outcome for the three-instruction
example from Dudenhefner.

The local sources are [Round 17](../../../jca/agent-collab/round-17-three-branches.md),
[Round 26](../../../jca/agent-collab/round-26-fixed-template.md),
[Round 35](../../../jca/agent-collab/round-35-required-example.md),
[Round 36](../../../jca/agent-collab/round-36-linear-examples.md),
[the two-implication section](../../../jca/paper/sections/two.tex)
and [the interpolation appendix](../../../jca/paper/sections/appendix.tex) (`app:interpolation`).

# Two implications over rational and arbitrary trees

The [FSCD draft](../../../jca/paper/sections/conclusion.tex) (`sec:conclusion`, “Rational and infinite trees”)
reports that joint constraint abduction with two implications stays
undecidable when a value can contain itself. **Halting reduces to answer
existence in both domains.** One constant and one binary constructor
suffice. The two implications have one equation on each side.

[Halting/Trees.lean](../Halting/Trees.lean) proves both equivalences for
the **same four equations**. Here `M` is a deterministic Turing machine,
`qs` and `as` enumerate its states and tape symbols, and `w` is its input.

```text
Halting.rational    (question M qs as w).Yes          ↔ M.Halts w
Halting.infinite    (question M qs as w).Unrestricted ↔ M.Halts w
```

The question uses [plain JCA](../../../jca/paper/sections/prelim.tex) (`def:jca`)
without a quantifier prefix. An answer is a single finite conjunction
of equations that may use private variables. For each row `D ⇒ C`,
some assignment must satisfy the answer and `D`. Every such assignment
must satisfy `C`. The two witnesses may differ. [Pack.lean](Pack.lean)
defines this question as `Plain.Yes` over rational trees. The unrestricted
domain admits every ranked tree. Both domains include finite trees.

## Why the finite proof breaks

A [rational tree](../Rational/Core.lean) gives a constructor or absence at
each finite address. A finite table closed under children contains all
its distinct subtrees. A self-loop can therefore represent `x = f(x,x)`.
[Graph.lean](../Rational/Graph.lean) unfolds finite graphs into trees.
[Bisim.lean](../Rational/Bisim.lean) proves equality by matching each
constructor and continuing at its children.

One direction of finite reasoning survives.
[`Rational.Sound.transfer`](../RationalSound/Transfer.lean) takes an
entailment over a nontrivial finite-tree algebra with a satisfiable
premise. Every rational solution obeys each binding of the successful
finite unification run. The entailment thus persists even after an
arity-preserving map of the symbols. Apply the theorem to
`answer ∧ D ⇒ C`. The finite consistency witness supplies the premise
model, so the same answer still works over rational trees. The
[cycle example](../RationalSound/Cycle.lean) shows why that witness
matters. The premise `x = s(x)` entails `x = a` vacuously over finite
trees and has a rational counterexample.

The [slot lemma](../../../jca/paper/sections/two.tex) (`lem:slots`) excludes a
parameter from protected data because its presence would make a finite
tree a proper subtree of itself. [Collapse](../RationalTransfer/Collapse.lean)
shows exactly what goes wrong. In every output of the original binary
reduction, both proof lists can repeat the first cell forever. The
conjunction of both conclusions then answers both rows. Even the
incompatible goals `x = a` and `x = b` pass.

## How the new equations force finite data

1. **Read an answer as two observations.** A slot is a coordinate fixed
   in each premise by a constructor-rooted term called a pin.
   [Rational unification](../RationalMGU/README.md) presents the answer
   by a finite graph. A slot whose head changes between rows must read a
   parameter. Distinct pairs of slot values force distinct parameters.
   [Replay](../RationalReplay/README.md) freezes the others at a constant
   and solves the guarded equations. Each coordinate pair now reproduces
   a slot pair or has the same constructor with recursively related
   children. This relation, `Generated`, allows cycles.
2. **Watch both values of each original coordinate.**
   [Compiler.lean](Compiler.lean) adds [pins](../RationalPins/README.md)
   and an ordinary coordinate for each [edge test](Test.lean). The two
   conclusions specify its two values. [Separate.lean](Separate.lean)
   checks that the new slots still have distinct pairs and changing heads.
   The [monitors](../RationalTrees/README.md) force the clock in each
   successive list cell to advance by one tick. A list that never stops
   would have infinitely many distinct subtrees. At a reachable exit
   the watched datum is finite. Two monitors with disjoint
   colours force its leaves back to the original constant. Removing the
   clock increment [admits a cyclic counterexample](../RationalTrees/Idle.lean).
3. **Recover the finite proof.** [Read.lean](Read.lean) restricts
   generation to the finite observations. No monitor slot can occur
   there, since at least one of its values uses a fresh symbol.
   [RationalTransfer](../RationalTransfer/README.md) reconstructs a finite
   tuple and proves that each premise determines its activation. This
   recovers relevance at every activation. Conversely [Write.lean](Write.lean)
   fills the auxiliary coordinates with finite traces and builds a common
   answer. [Final.lean](Final.lean) composes this equivalence with the
   [reduction from simultaneous rigid E-unification](../Chains/README.md).

The original pins satisfy [`Admissible`](Separate.lean). Their heads
change, their value pairs distinguish slots and each value contains the
original constant along a path of original forks. [`reduction`](Write.lean)
applies to any pins with these properties. It equates answer existence
after adding the monitors with [`Observations`](Read.lean), the two
finite valuations and their joint derivations before adding the monitors.

[Counts.lean](Counts.lean) counts roster entries before packing. Per
original ordinary coordinate there are four monitors, 992 additional
slots and 288 additional conclusion equations per row. The ordinary
roster grows by a factor of 545.

## Which alphabet and tree domain?

| Result | Target |
| --- | --- |
| [`reduction_sreu`](Final.lean) | Monitor alphabet indexed by the input |
| [`reduction_fixed`](Fixed.lean) | [Thirteen symbols](../RationalCode/README.md) |
| [`Compact.reduction_sreu`](../RationalCode/Compact/README.md) | One constant and two binary symbols |
| [`rational_binary`, `infinite_binary`](Minimal.lean) | [One constant and one binary symbol](../BinaryCode/README.md) |
| [`Branching.rational`, `Branching.unrestricted`](../BinaryCode/Branching.lean) | Any signature with a constant and a symbol of rank at least two |

The clock argument uses rationality. [Infinite](../Infinite/README.md)
proves a separate result for **each fixed candidate answer**. A rational
valuation can preserve the truth and falsity of finitely many equations
under an arbitrary tree valuation. Apply this to a consistency witness
or a counterexample to relevance. [`Plain.same`](Infinite.lean) therefore
transfers answer existence even though unrestricted trees can carry all
the clocks at once.

## Halting, search and the encoding boundary

[Halting/Rigid.lean](../Halting/Rigid.lean) connects the
[Turing machine simulation](../Turing/README.md) and
[stack histories](../StackLog/README.md) to three rigid equations with
ground hypotheses. [Numbered/Bits.lean](../Numbered/Bits.lean) encodes
the resulting four target equations on a bit stream. Its diagonal
theorems `no_rational` and `no_infinite` exclude a machine that receives
the original **program code**, always halts on valid codes and decides
the translated question. To exclude a standalone decider on target
bits by this argument inside Lean, one still needs to prove that a
machine can compose the translation with that decider.

[RationalSearch](../RationalSearch/README.md) enumerates finite answer
graphs. [BinaryInput](../BinaryInput/README.md) parses arbitrary target
bits and runs a bounded search. Some stage accepts exactly the positive
inputs in either domain. Failure at one bound leaves the question open.

From `lean/` build the modules used here.

```sh
lake build JCA.RationalWire JCA.RationalSound JCA.Halting JCA.Numbered JCA.BinaryInput
```

Try the [small cyclic examples](../BinaryInput/Controls.lean) in Lean.

```lean
import JCA.BinaryInput
open JCA.BinaryInput
#eval accept Controls.yes 1  -- true
#eval accept Controls.no 1   -- false
```

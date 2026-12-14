# From ground hypotheses to two binary implications

Run `lake build JCA.Chains` from the `lean` directory.
[System.reduction](Reduction.lean#L65) composes the
[two-chain construction](../../../jca/paper/sections/appendix.tex) (`app:chains`)
with the [binary reduction](../BinarySignature.lean). It proves

```lean
HasAnswer R.compile.D R.compile.C ↔ ∃ d, R.Solves d
```

The source [System](Source.lean) has one binary symbol, a nonempty
finite set of constants and a finite set of variables. Each goal has its
own list of ground equations. One substitution must solve every goal
modulo its own congruence. Goals, constants and variables have finite
enumerations. The construction uses decidable equality on goal names and
constants. The target has two implications over one constant and one
binary symbol. [System.shape](Reduction.lean#L69) checks that each side
of each implication contains one equation. [HasAnswer](../Answers.lean)
allows extra variables in the answer.

## Why the three checks work

[Compile.lean](Compile.lean) gives each goal its own colour. A coloured
copy of a term renames all its constants and variables. The three new
goals check the following properties.

1. **Test.** Under the union E of the copied hypotheses, the coloured
   goals hold.
2. **Colour.** D collapses every tree of colour i to the reference
   constant of colour i. Under E ∪ D each variable copy collapses to the
   constant of its designated colour.
3. **Synchronize.** S identifies the copies of each constant. Under S
   each variable copy equals the copy in the reference colour.

The first two goals form one chain. The third stands alone.
[Tuple.lean](Tuple.lean) packs the component equations of each goal
using a fresh binary cell and a terminator. Projecting a cell preserves
congruence because no hypothesis has a cell at its root.
[Occurrences.lean](Occurrences.lean) counts the payload of the first
goal. Each original goal contributes exactly its written nodes, counting
multiplicities in the enumeration.

[Forward.lean](Forward.lean) lifts every solution to its coloured copies.
For the converse, a substitution may initially contain tuple symbols or
mix colours. [Isolation.lean](Isolation.lean) shows that the colour check
rules out both. [Normalization.lean](Normalization.lean) characterizes
congruence under S by literal equality after recolouring all constants.
Finally a conversion under E between trees of colour i gives a conversion
using only the original rules of i after erasure. Thus the substitutions
solving the three goals are [exactly](Reduction.lean#L38) the families
of copies of source solutions.

[System.binary](Reduction.lean#L58) can take any original goal as the
reference colour. `System.compile` adds a vacuous goal to supply a
reference even for an empty system. Both versions retain harmless
reflexive equations for the reference colour.

## What breaks if the test sees D

[Controls.lean](Controls.lean) changes the first goal to use E ∪ D.
That change makes **every** source substitution pass. Each pair of
coloured sides collapses to the same constant. With two distinct
constants, the goals `x = a` and `x = b` without hypotheses then give
a false positive. Lean checks rejection by the original reduction and
acceptance after adding the hypothesis `a = b` to just the first goal.

## Size and scope

[Input.lean](Input.lean) takes a bound n on each of the lists of goals,
constants and variables, each hypothesis list, and two tables of
subterms closed under children. One table covers the open goals and the
other the ground hypotheses. They may share repeated nodes.
`System.finite` supplies an explicit bound using fully written trees.

[Graphs.lean](Graphs.lean) and [Bound.lean](Bound.lean) construct tables
for the three-goal system with bound `chainBound n = 20n² + 14n + 7`.
Adding a reference goal first costs at most one extra unit in n.
[System.Input.output](Output.lean) gives a single acyclic circuit with
at most [graphBound](../Instance/Size.lean) `(chainBound (n+1))` gates.
Its eight outputs are the ranked terms of the actual target equations,
in row order with the premise first.

The circuit bound concerns representation size. The proof uses
classical choice to obtain gate indices and leaves execution time open.
The starting point is SREU with ground hypotheses.
[Halting.finite](../Halting/Trees.lean) supplies the source instances
directly from tape machines. [FixedAlias](../FixedAlias/README.md)
shows how to use only two rigid equations at the source.

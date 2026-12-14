# Finite binary instances

The [binary reduction](../../../jca/paper/sections/appendix.tex) (`app:binary`) has
two rows. Each row has one premise equation and one conclusion equation.
Run `lake build JCA.Instance` from the `lean` directory.

## From numbered hypotheses to equations

[Enumeration.lean](Enumeration.lean) assigns tags to the original symbols
and the list constructors. The first `m` tags belong to the wrappers.
The source [Problem](../Agreement.lean) supplies the numbered hypotheses
and the two chains. An `Index` gives finite lists covering the goals and
data and a membership test for each goal's hypotheses. Repetition in a
list is harmless. [Plan.lean](Plan.lean) filters the protected coordinates
and builds a ground identifier from the goal number, the mode and the
side of the hypothesis. Mode zero identifies the end template.

[Symbolic.lean](Symbolic.lean) writes the templates with variables for
the data and protected coordinates. [Reduction.lean](Reduction.lean)
proves that evaluating the equations at any assignment gives the
premise and conclusion from [Rows.lean](../Rows.lean).
[Equations.lean](Equations.lean) packs a conjunction into one equation
between two lists, preserving exactly the satisfying assignments.
`Index.reduce_iff` applies [binary_iff](../Construction.lean) to these
packed equations. It characterizes answers by tuple patterns.
[BinarySignature.lean](../BinarySignature.lean) proves the corresponding
`Index.reduction` for answers given by finite conjunctions of equations.

[Witness.lean](Witness.lean) proves that **each row alone admits any
assignment of the data**. Even so, no assignment satisfies both premises
once there is a goal. The two witnesses to consistency must differ.
[Control.lean](Control.lean) tests the extra requirement of a common
answer. Put `x = a` and `x = b` in opposite groups. With no hypotheses
there is no answer. Adding the hypothesis `a = b` to the first goal
alone gives an answer with `x := b`.

## One graph for eight roots

[SourceSize.lean](SourceSize.lean) takes a bound `n` on the total length
of two tables of source subterms, one for the goals and one for the
ground hypotheses. Each table contains its roots and is closed under
children. The same `n` bounds the maximum arity, the parser's tag bound,
and the lengths of the goal and data lists. [Finite.lean](Finite.lean)
constructs such tables by traversal. The theorem applies equally to
tables with shared subtrees.

[Graph.lean](Graph.lean) counts a shared root once per table entry.
Expanding a term stops at a child whose encoding is already in the table.
[MacroSize.lean](MacroSize.lean) counts the wrappers and argument lists.
[RowSize.lean](RowSize.lean) adds the markers and counts the slots.
[Size.lean](Size.lean) proves the following bound for the two rows together.

```
nodeBound n  = n (4n + 12) + 10n + 19
slotBound n  = 2n (1 + 2n)
sideBound n  = nodeBound n + 30n + 38
graphBound n = n · nodeBound n + 8 (1 + slotBound n · (sideBound n + 5))
```

In [Circuit.lean](Circuit.lean), `Index.Input.circuit` produces an
acyclic graph with at most `graphBound n` gates and eight ordered outputs.
Each gate is a constant, a variable or a fork with two child indices.
The variable list has length at most `3n + slotBound n`. This is a size
bound on the representation. The proof uses classical choice to select
indices and does not analyze the running time of the Lean definitions.

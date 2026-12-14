# Changing the signature of a JCA instance

Run `lake build JCA.Branching` from `lean/`. The statements below live in
`JCA.Branching`. Each uses the [equational definition of an answer](../Answers.lean).
Extra variables are allowed. Different rows can have different witnesses.

## The reduction

The [last step of the two-implication proof](../../../jca/paper/sections/two.tex) (`thm:two`)
chooses a constant `a` and a constructor `F` with at least two arguments.
[Padding.lean](Padding.lean) translates `f(s,t)` to `F(s,t,a,…,a)`, translating
the children recursively. All other symbols of the target signature remain
available in answers.

* [Chains.lean](Chains.lean) proves `Padding.chains`. A finite system of
  rigid equations with ground hypotheses over a binary constructor and
  constants has a solution exactly when the translated JCA instance has an
  answer. The proof includes the empty system. `Padding.shape` counts one
  equation on each side of each of two implications.
* [Circuit.lean](Circuit.lean) proves `Padding.output`. One shared gate for
  the padding constant suffices. Each old fork becomes one ranked gate
  with a child pointer in every argument position. In the notation of the
  [chain construction](../Chains/README.md) the eight roots use at most
  `graphBound (chainBound (n+1)) + 1` gates. This counts gates. The width
  of a gate is bounded for a fixed target signature.
* [Example.lean](Example.lean) proves `Padding.example_reduction` for the
  [partial example corollary](../../../jca/paper/sections/two.tex) (`cor:example`).
  Keep one implication. Move the other conclusion into its premise and
  pack that conjunction into one equation. The second row now has an
  empty conclusion.

The statements prove equivalence of existence. The external hardness
theorem for rigid equations, running time and the fixed-machine corollary
remain outside these proofs.

## Why the reverse implication works

For a binary instance, padding an answer preserves consistency by
construction. Relevance needs more care. The new implication must hold
even on target trees that contain other symbols or unexpected padding.

[Frames.lean](Frames.lean) proves a general forward theorem. Interpret
each source symbol by a target term containing every argument at least
once. A descent through matching constructors in a successful
[unification run](../Unification.lean) still forces equality of the
selected children. Thus every solution of the translated premise obeys
the translated bindings. Those bindings already equalize the conclusion.
This argument works even when the interpretation identifies two symbols.

Going back, keep the first two children of `F` and encode the arguments of
other symbols in binary lists. Projecting a target pattern can lose
information in a padding field. This raises a question about each new
match of the projected premise. Can we realize it in the original
target pattern?

[Bundle.lean](Bundle.lean) unpacks the written premise equation.
[Slots.lean](Slots.lean) uses the two consistency witnesses to force
distinct bare parameters on the left sides. Every right side begins with
a constructor. At a witness for a given row, each parameter on the right
therefore has a strictly smaller value than the corresponding left
parameter. This gives an order in which to restore the lost information.

[Lift.lean](Lift.lean) starts with arbitrary lifts of the parameter values
and recomputes the left parameters. Each update preserves the projection.
The values stabilize in the order just established. [Reduction.lean](Reduction.lean)
proves `Padding.reflect_iff` for the two premises with **any** binary
conclusions. [Freeze.lean](Freeze.lean) also shows that the left parameters
are uniquely determined once the others are fixed. For the partial example,
fix the other parameters to the example witness. The original implication
still has a match and every match of the example gives its intended values.

## Prefixes

[Match.lean](Match.lean) proves `Padding.input_iff` when premises mention
only inputs. A fresh input parameter can be lifted just by padding its
value. [Directed.lean](Directed.lean) proves `Padding.directed_iff` for any
family of rows in which each premise either mentions only inputs or
assigns distinct inputs terms in earlier coordinates. In the latter case
the prefix itself supplies the order for recomputing the parameters.
This covers rows `h = s(data)` of the
[three-block interpolation family](../../../jca/paper/sections/two.tex) (`thm:three-block-two`).

## The boundary for arbitrary instances

When the chosen constructor is binary, `Padding.extension` and
`Padding.prefix_extension` work for **all** ordinary and prefixed instances.
Both interpretations retain every argument. This strengthens the
[remark on extension](../../../jca/paper/sections/two.tex) (`rem:extension`) for signatures
already containing a binary constructor and a constant.

For higher arities the restriction to particular premises matters. Write
`b = f(a,a)`, `c = f(a,b)` and `d = f(b,a)`. Consider the two implications

```
x = b                         ⇒  i = a ∧ j = a ∧ k = a
i = b ∧ j = c ∧ k = d         ⇒  ⊤
```

[Counterexample.lean](Counterexample.lean) shows that each of `i,j,k` must
be a distinct parameter. Its value changes root between witnesses, and
the second row separates the three. All three must occur in the term for
`x`, since otherwise changing the omitted parameter preserves the first
premise. A term matching `f(a,a)` has room for at most two. With a ternary
constructor the answer `x = F(i,j,k)` works. [Boundary.lean](Boundary.lean)
checks the same obstruction with [one equation per side](Pack.lean) and
for every arity at least three. Under `∀ i j k ∃ x` the first row alone
suffices.

There is a stronger obstruction when the target signature consists of
one constant and one constructor of arity `m ≥ 2`. Allow **any fixed
term contexts** as the interpretations of the source symbols. Variables
stay variables. Translate both sides of each equation independently.
[Obstruction.lean](Obstruction.lean) proves `interpretation_boundary` and
`two_row_boundary`. Reflection for every instance is possible exactly
when `m = 2`, even if the source constant can be encoded by a compound
term. Two rows on four names with one equation per side suffice to test
the obstruction.

To see the main step, call the images of `a,b,c,d` respectively `A,B,C,D`.
If a match against `B` can expose three independent copies of `A`, the
same example works directly. Otherwise [Three.lean](Three.lean) shows
that in the constructor context at most one child can contain both
argument names. Two children suffice to witness the two arguments,
leaving a literal leaf in a third child. [Combine.lean](Combine.lean)
uses that leaf to build three patterns whose first values are all `A`
and whose second values are `C,D,B`. At a child with just one argument
the third pattern copies one of the first two. Only the child containing
both arguments needs the extra leaf. This works for an arbitrary encoding
of the constant. An interpretation dropping an argument already fails on
a ground equation differing there.

These obstructions concern fixed constructor interpretations. They do
not exclude reductions that inspect the instance or add auxiliary
variables.

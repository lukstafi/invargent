# One monadic implication and one required example

[Tandem.reduction](Reduction.lean) translates a system of word equations
to a single ordinary implication under a prefix, plus a partial example.
The example is a second implication with an empty conclusion as in
[round 35](../../../jca/agent-collab/round-35-required-example.md).
It requires some tuple in the answer relation to satisfy a list of
equations. It may share values across positions.

The signature has a constant a and a unary letter g. Every other symbol
has arity at most one. The word alphabet consists of all the unary
symbols. With at least two letters, composing with the [direct
compiler](../Direct/README.md) reduces the general question of existence
to this two-row form. [Groups](../Groups/README.md) removes the prefix
using a third row.

## The fixed row

For n slots the [prefix](Positions.lean) and the entire first row are
fixed. Choose n initial data Zᵢ. Then alternate an input Hᵢ with an
output Yᵢ, for i from 0 through n−1. The implication is

    (all Yᵢ = Zᵢ)  ⇒  (all Hᵢ = a).

[Shape](Shape.lean) proves that every fresh pattern passing this test
has the following form for some words wᵢ and distinct parameters pᵢ.

    Hᵢ = pᵢ,   Yᵢ = wᵢ(pᵢ),   Zᵢ = wᵢ(a).

The prefix supplies the parameters. They are absent from the initial
data. Each must occur in some output, since otherwise changing it at a
premise witness leaves the premise true and breaks the conclusion.
Only the last output can contain the last parameter. A monadic pattern
has just one leaf. [Force](Force.lean) works backwards to identify
every dependency.

Why must the initial data be ground? [Anchor](Anchor.lean) changes the
final constant of every non-input parameter to g(a). For every Zᵢ
with a variable leaf, change Hᵢ from a to g(a) as well. The premise
still holds. The conclusion precludes any such Zᵢ.

[Example](Example.lean) also proves the converse. For any partial
example, each valid projected answer is the whole family given by
these equations for some w. Distinct answers are disjoint, so every
one is maximal under inclusion.

## What the example specifies

[Gate compilation](Gates.lean) reserves a slot for every word name and
another for each gate in the [suffix expansion](../Words/Normalize.lean).
To express a product xy = u, use gate slot i and three equalities.

    Zᵢ = Zₓ,   Hᵢ = Zᵧ,   Yᵢ = Zᵤ.

Cancelling a reads the product. A unit, letter or copy gate compares
the initial data directly. [measured](Meter.lean) constructs the two
rows of a numbered system in at most 630L + 76 ticks. The output size
is at most A + 14 + 99L, where L counts name slots, equations and word
tokens, and A counts signature entries. The [cost conventions](../Direct/README.md)
are the same as for the many-row compiler.

## Removing the prefix for one letter

[Growth.plain](Three.lean) handles any example when there is just one
letter. Add a third implication. Put dᵢ = n+i.

    (all Hᵢ = g^dᵢ(a))  ⇒  (all Yᵢ = g^dᵢ(Zᵢ)).

Compare the first and third witnesses. The values of Hᵢ start with
different symbols, so its pattern must be a parameter. When a term
changes, its size changes by exactly the change at its leaf. Keep the
non-input parameters fixed and vary the inputs as prescribed.
[Growth](Growth.lean) proves that Yᵢ has to grow by dᵢ, while Zᵢ stays
fixed. Two positive changes would add up to at least 2n. Varying a
non-input parameter rules out any variable leaf in Zᵢ. In the other
direction, words over one letter commute with the added powers.
`Growth.three_sat` composes the construction with the 3-SAT reduction.

## Exponential answers with fixed row counts

[Series](Series.lean) uses n+1 slots. The partial example sets
Z₀ = g(a), all Hᵢ = Zᵢ and Yᵢ = Zᵢ₊₁ for i < n. Each step doubles a word.
For the plain version use the third row above with **all dᵢ = 1**.
This special example works with additional unary letters too.

The third row no longer identifies which parameter each Yᵢ uses.
But if it uses Hⱼ, the example gives wᵢ₊₁ = wᵢ wⱼ.
[Increasing](Increasing.lean) shows the lengths increase strictly, so
j ≤ i. This restores the [diagonal argument](Diagonal.lean).
[Exponential](Exponential.lean) shows that each version has exactly
one projected answer. Any graph representing its answer equations,
even with arbitrary private variables, needs at least 2ⁿ+1 constructor
nodes. The sizes in `Direct.size` are A+18n+21 for the prefix pair
and A+26n+30 for the three plain rows.

## Replay

From the repository root run

```sh
cd lean
lake build JCA.Tandem
lake env lean --stdin <<'LEAN'
import JCA.Tandem
open JCA.Tandem
#eval Controls.counts true
#print axioms measured
#print axioms Series.forced_graph
LEAN
```

[Controls](Controls.lean) uses X = ab twice and swaps the letters
in one copy for the negative case. The positive case has 26 slots,
399 units of written size and 2,538 ticks. The one-letter control
rejects X = gX.

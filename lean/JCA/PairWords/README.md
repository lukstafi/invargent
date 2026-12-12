# Word equations in two plain monadic rows

[PairWords.reduction](Reduction.lean) expresses an arbitrary word system
by **one plain implication and one partial example**. There is no
quantifier prefix. Fix a monadic signature with a constant a and two
distinct letters g and b. These three symbols suffice. The target may
contain other unary letters and constants. We number the source letters
injectively from zero.

The [numbered compiler](../PairRun/Measured.lean) bounds work and size.
[Twice](../Twice/Reduction.lean) proves a stronger restriction on how
many times one blank has to appear in the example.

## The plain implication

For n groups the whole implication is fixed. Group i has one datum Zᵢ
and n+2+(n+2)i ports. Each port has a marker Hᵢⱼ and an output Yᵢⱼ.
Put αᵢ = b gⁱ b(a). The [implication](Rows.lean) is

    (every Yᵢⱼ = Zᵢ)  ⇒  (every Hᵢⱼ = αᵢ).

The example asks for an instance in which every marker begins with g.
Within a group the markers take distinct values. A solution can assign
a word wᵢ to each group, store wᵢ(αᵢ) at Zᵢ, give every marker its own
parameter and apply wᵢ to that parameter at the matching output.
[Supply](Supply.lean) proves this construction works.

Why must any other answer reveal words? Every marker has to be a bare
parameter because its root changes. Varying this parameter at the first
witness would break its pin. Therefore it occurs in some Y or Z.
At that group the common value ends with αᵢ. Different group endings
are incomparable as suffixes. Every marker group occurs somewhere and
there are just as many output groups. This gives a permutation.
[Coverage](Coverage.lean) uses the increasing group capacities to force
the identity permutation.

For d ports there are d+1 coordinates Y and Z. All d marker parameters
must occur. If any coordinate is ground, there is [no room](Spare.lean)
for another parameter. Now change the final constant of every parameter
except the markers of groups with a ground coordinate. In such a group
nothing changes. In the other groups the common values all change in
the same way, so the premise survives. The conclusion rules out any
such group. [Ground](Ground.lean) deduces that each output of group i
is either wᵢ(αᵢ) or wᵢ applied to **some** marker in group i.

## Wiring the example

Each word name gets a base group. Each [gate](Sample.lean) has four
groups for its left operand, right operand, result and a twin of the
right operand. Each base marker gets a different fixed ending. An
operand or result group shares exactly one of these endings with its
designated base group. Equating two outputs at the example forces the
two words to agree by cancellation. The port used for the link is the
address of the receiving group.

The four groups of gate j also have a special ending δⱼ. Let X, Y, Z
be their left, right and result words. The right group and its twin
share only δⱼ. Equating their principal outputs forces the right
output to be Y(δⱼ). The first marker of the left group takes precisely
that value. Thus it also ends in δⱼ. When the left and result outputs
agree, they must both use that ending. [Products](Products.lean) reads

    X(Y(δⱼ)) = Z(δⱼ),   hence X ++ Y = Z.

[Menus](Menus.lean) enumerates the possible endings. [Trace](Trace.lean)
also proves that a product comparison alone forces the right ending.
This is what allows the paired example to dispense with the twin test.

## Why a code is needed

The exceptional marker Y(δⱼ) has to start with gg. Every other marker
of the left group starts with gb. This guarantees distinctness without
knowing Y. [Code](Code.lean) sends letter i to gg followed by i+1
copies of b. The empty word stays empty and δⱼ begins with gg.

A candidate answer may use words outside the code. The decoder reads
each g with the run of b's immediately following it, ignoring unassigned
run lengths. Concatenation is preserved whenever the right input is
empty or begins with g. Since Y(δⱼ) starts with gg, that condition
holds even if Y has just one letter. Cutting inside the b run would
lose this guarantee. [Forward](Forward.lean) supplies the converse.

## Replay

From the repository root run

```sh
cd lean
lake build JCA.PairWords
lake env lean --stdin <<'LEAN'
import JCA.PairWords
open JCA.PairWords
#eval Controls.stats
#print axioms reduction
#print axioms Controls.verdict
LEAN
```

[Controls](Controls.lean) checks X = ab twice, then reverses the second
word to reject the instance. A single unit gate uses 5 groups and 220
coordinates. The two rows have 105 and 111 premise equations, with
105 and 0 conclusion equations.

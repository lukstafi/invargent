# Forcing finite observations over rational trees

A rational tree can contain itself as a proper subtree. In the
[finite-tree proof](../../../jca/paper/sections/two.tex) (`lem:slots`) that
possibility would let a proof slot occur inside its own protected data.
The [FSCD draft](../../../jca/paper/sections/conclusion.tex) (`sec:conclusion`, “Rational and infinite trees”)
reports that two implications remain undecidable.

The construction here uses a different property. A rational tree has
only finitely many distinct subtrees. Force a list to carry clocks
0, 1, 2, … in successive cells and it must eventually stop. That gives
the monitor a finite number of steps in which to grow the watched datum.
Nothing in the monitor prescribes how many steps it may take.

Run `lake build JCA.RationalTrees` from the `lean` directory.
[Sound.lean](Sound.lean) proves `sound`. Every coordinate under watch in
a successful replay is a finite tree over the original constant a and
binary symbol f. [Complete.lean](Complete.lean) proves `complete`. Any
family of such observations admits finite traces. The two observations
of a coordinate can be different.

## What can a pair of observations express?

Write Γ(x,y) when a single rational pattern gives x in the first row and
y in the second. [Replay](../RationalReplay/README.md) gives a local
test. Either the pair is the pair of values of a slot, or it has the same
root symbol in both rows and corresponding children again satisfy Γ.
The latter option includes literal identity, even for infinite trees.

Each edge test below uses one ordinary coordinate. The two conclusions
equate its observations to the prescribed endpoints. Slot equations
supply the special pairs. A pair is available to *every* edge test, so
the proof has to exclude using another edge's slot or a literal instead.
[Relation.lean](Relation.lean) even allows a proof to forget the
orientation of each step independently when reasoning backwards.

## Two rows of lists

For one watched first-row observation x, use sixteen lists Aᵢ in that
row and sixteen lists Bⱼ in the second. Each cell contains a tag, a
unary clock, a tree of data and the list tail. Initially Aᵢ has tag i,
time zero and one data leaf. The tag, clock base and data leaf have
different private symbols indexed by the monitor, side and vertex.

Indices are taken modulo 16. [Network.lean](Network.lean) requires

* Γ(Aᵢ, Bⱼ) for j − i in {0, 1}, the forward edges.
* Γ(tail(Aᵢ), Bⱼ) for j − i in {3, 7}, the backward edges.
* Γ(x, exitⱼ) for j mod 8 < 4, the bridges.

Swap the two observations to watch a second-row value. Give each watched
value two monitors with disjoint private alphabets.

The following table suppresses the monitor and side in subscripts.
`L` is the cell constructor, `N` the empty list, and `S` a clock tick.

| Slot | First observation | Second observation |
| --- | --- | --- |
| Tag, any edge | tagᵢ | tagⱼ |
| Clock, forward | zeroᵢ | S(zeroⱼ) |
| Clock, backward | zeroᵢ | zeroⱼ |
| Copy, any edge | leafᵢ | leafⱼ |
| Grow, forward | leafᵢ | f(leafⱼ,leafⱼ) |
| Bridge | a | leafⱼ |
| Stop | N | L(tagⱼ,stampⱼ,exitⱼ,N) |

The stamp and exit variables let the last cell hold a clock and a datum
of arbitrary finite size. Neither variable is assumed finite at the start
of the proof. Additional slots from the original reduction must contain
a literal a on both sides, independently of the valuations of their
other coordinates.

## Why every successful replay stops

The four offsets have distinct nonzero ordered differences modulo 16.
Hence the two incoming forward neighbours of a vertex share only that
vertex, even when *all* edges are considered without orientation.
The same holds for backward neighbours. Among the two backward
neighbours exactly one is a bridge. [Graph.lean](Graph.lean) checks
these facts.

Suppose a whole layer of A lists has its proper tags, clocks at n and
finite payloads with only their own leaf colour. Two forward tests
determine each next B cell.

* A literal cannot copy both distinct incoming tags. The only common
  output tag belongs to the intended B vertex. At a clock, the same
  argument at the base of the tick chain forces time n+1.
* A payload observed from a single colour can retain that colour or
  acquire a neighbouring colour at each leaf. A bridge can also introduce
  a. The original slots cannot act on this input because it contains
  no a. Intersect the two resulting palettes. Only the intended output
  colour survives. On a backward step the non-bridge neighbour excludes
  a. These arguments work with arbitrary mixtures of copying, growth
  and literal use at different subtrees.

The backward tests now determine the tails of A. They either preserve
the new time and return to the initial side, or use a stop port. A stop
at one tail forces its bridge neighbour to stop too. The tag identifies
which exit is then the actual finite payload. No assumption of simultaneous
termination at every vertex is needed.

If no such exit is reached, the same argument repeats on the next layer.
The first A list then contains the distinct clocks at all natural numbers
among its descendants, contradicting rationality. At the reached bridge
the watched x is finite and its leaves can only be a or colours of this
monitor. Its twin forces the leaves to be a alone.
[Tag.lean](Tag.lean), [Clock.lean](Clock.lean),
[Payload.lean](Payload.lean) and [Propagation.lean](Propagation.lean)
give the individual steps.

## Building witnesses

[Shapes.lean](Shapes.lean) grows any finite binary shape from a leaf
by splitting selected leaves. A forward step performs those splits
while advancing the clock. The backward step changes only colours.
At the end use a final stationary shape step and stop, setting each
stamp and exit to its actual last value. [Images.lean](Images.lean)
and [Complete.lean](Complete.lean) give finite derivations for every
edge and for all auxiliary observations paired with themselves.

The network theorems use a larger finite signature and apply to rational
replays. They do not assert that every infinite-tree solution of the
edge tests has finite data. The passage from the tests to ordinary
equational answers uses the guarded replay and the compiled equations.

## A control that removes the tick

[Idle.lean](Idle.lean) gives both implications the same demand
`x = f(x,x)`. Keep every monitor equation except for the forward clock
ports, where `S(zeroⱼ)` becomes `zeroⱼ`. One-cell cycles now satisfy
all edge tests. No list ever stops. The bridge observations can take
the same infinite value as x.

`Idle.accepts` builds an equational answer for this altered system.
`Idle.rejects` proves that the unmodified compiler rejects the same
demand. The single change matters even with all the colour and tag
checks still in place.

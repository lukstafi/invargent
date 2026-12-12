# One constant and one branching symbol

[Branching.lean](Branching.lean) starts with a
[finite system of rigid equations with ground hypotheses](../Chains/README.md).
Choose a constant and a symbol of rank at least two in the target alphabet.
The compiler writes two implications, each with a single equation on each
side. For a system `M` and a choice `L`, Lean proves

```lean
L.rational M     -- (L.source M).Yes ↔ ∃ env, M.Solves env
L.unrestricted M -- (L.source M).Unrestricted ↔ ∃ env, M.Solves env
```

The first theorem allows rational trees. The second allows arbitrary
infinite trees. A single finite system of answer equations must activate
both rows and validate each row at every activation. It may use extra
variables. [Wide/Search.lean](Wide/Search.lean) proves that whenever
an answer exists, **one equation using only the two chosen symbols**
works in both semantics. The target alphabet can be infinite.

## How a slot keeps two different heads

The [monitor compiler](../RationalWire/Final.lean) gives each slot a
definition in each row. A definition is a pin, a term with a constructor
at the root. The two heads differ. The pair of values identifies the
slot under every pair of assignments to ordinary coordinates. The
[replay criterion](../RationalReplay/README.md) uses both properties.
It characterizes answers by two observations in which the corresponding
coordinates are jointly generated. Each joint step uses a slot pair or
a common constructor with jointly generated children. Steps can repeat
forever.

The binary alphabet has only two possible heads. One pin must therefore
become the bare constant. [Apply/Instance.lean](Apply/Instance.lean)
selects a class of nullary symbols called stops. Each slot has exactly
one stop head. [Syntax.lean](Syntax.lean) numbers the symbols below
`m` and uses the following contexts, with constant `a` and fork `F`.

```text
label(0)   = F(a,a)
label(k+1) = F(a,label(k))
pair(x,y)  = F(F(F(a,x),a),y)
W(k,t)     = F(label(0),pair(label(k),t))
```

A stop with number `k` receives wrappers 0 through `k−1` around `a`.
Every other constructor gets all `m` wrappers around a pair containing
its label and a list of encoded arguments. In a slot with stop number
`k`, remove the first `k` wrappers from both values. This exposes
`a` and a fork headed by wrapper `k`. Conclusions substitute the original
slot definitions before encoding. [Forward/Wrap.lean](Forward/Wrap.lean)
restores the shared prefix by common constructors. The forward proof
expands cyclic trees by solving guarded equations over their finite
[table of descendants](Forward/Template.lean).

## Why an arbitrary binary answer decodes

An answer can place a slot inside a tag. For example, replacing the
first atom in `F(a,a)` by an entire wrapper changes the literal tag.
The two observations still agree on a weaker test. The atom and the
wrapper have left spines of length zero and two. A finite even left
spine in one observation implies the same property in the other
([Spine.lean](Parse/Spine.lean)). The test fails on an infinite left
spine. [Label.lean](Parse/Label.lean) uses this test at each atom of
the expected label.

The pair has three forks on its left spine. The first and third have
odd left depth. The middle one has an even right child, while a wrapper
has a pair there, with odd left depth. No slot can erase any of the
three forks. [Pair.lean](Parse/Pair.lean) proves that both observations
split together, or both fail. The same argument reads an argument list
up to the declared arity.

[Read.lean](Read.lean) scans the wrappers in order. At step `k`, a
mismatch returns the stop numbered `k`, or a fixed default if no such
stop exists. At a slot with that stop number, the two scans recover
the original pins. At every other step both scans return the same
default. [Modes.lean](Modes.lean) also recovers the stop number from
the nonconstant endpoint, so the encoded pairs still identify slots.
[Sound.lean](Sound.lean) combines the successful and failed scans by
coinduction. [Correct.lean](Correct.lean) applies the replay criterion
in both alphabets. [RoundTrip.lean](RoundTrip.lean) proves exact recovery
of encoded rational trees and their joint generation relation.

## More symbols and larger ranks

[Wide/Image.lean](Wide/Image.lean) proves that the target is literally
the [binary question](../RationalWire/Minimal.lean) with the chosen
symbols and trailing children padded by the chosen constant. A decoder
can forget those children when recovering a binary witness. To prove
that a particular answer stays valid, we must detect differences in
padding too.

[Wide/Colour.lean](Wide/Colour.lean) gives each malformed subtree a
colour. A decoder sends it to the atom or the full infinite binary
tree according to its colour. On correctly padded layers every decoder
keeps the first two children. Together these maps separate arbitrary
target trees. Distinct malformed subtrees can have different colours,
and a malformed root can always take the opposite colour to a valid
root. At two valid roots, agreement descends to both children.

Thus an equality holds after widening exactly when it holds under
every coloured reading of the assignment. [Wide/Answer.lean](Wide/Answer.lean)
proves `satisfies_iff` for any fixed binary premise, conclusion and
candidate answer. The converse for **existence** of arbitrary answers
to compiled questions uses the pin hypotheses in
[Wide/Correct.lean](Wide/Correct.lean). The search runs on the binary
question and widens its first success. It needs no equality test or
enumeration of target symbols.

## Costs and alternatives

Let `n` be the length of the ordinary coordinate roster before monitors
and `m = 5 + 384 n`. These independent translations have different
hypotheses and costs.

* The [thirteen-symbol code](../RationalCode/README.md) retains the
  five structural symbols. Before packing it multiplies written
  occurrences by at most `m + 1`.
* The [three-symbol code](../RationalCode/Compact/README.md) permits
  two nonconstant heads at a slot. With `d = floor(log₂ m) + 1`,
  a monitor list of `w` occurrences becomes a packed equation with at
  most `(2d + 6)w + 2` occurrences.
* The [two-symbol bound](Apply/Smallest.lean) compares each packed
  equation to its packed monitor counterpart. The factor is at most
  `m(2m + 10) + 2m + 14`. Widening to rank `r` takes exactly
  `2k + 2` occurrences to `rk + 2` for an equation with `k` forks
  ([Wide/Size.lean](Wide/Size.lean)).

These bounds count written trees. Runtime and the size of a first
successful answer remain open here.

Run `lake build JCA.BinaryCode` from the Lean directory.
[Apply/Smoke.lean](Apply/Smoke.lean) measures an actual monitor slot.
[Apply/Smallest.lean](Apply/Smallest.lean) computes four equation sizes
for each of two trials and proves exactly one trial accepts.
[Controls.lean](Controls.lean) checks a malformed cyclic input, a tag
changed by a slot, and the failure of a shorter pair guard.

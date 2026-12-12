# One constant and two binary constructors

`JCA.RationalCode.Compact.reduction_sreu M` proves that a finite system
of simultaneous rigid E-unification goals has a common ground solution
exactly when `target M` admits a projected equational answer over rational
trees. Each of the two implications has a single premise equation and a
single conclusion equation. The target alphabet contains one constant
and two binary symbols.

The intermediate result `Code.transfer` applies to any numbered ranked
signature with a constant. It requires distinct pairs of slot values and
a two-colouring of the symbols that gives the two pins at each slot
opposite colours. Both pins may have nonconstant heads. Slots and
ordinary coordinates keep their names. The encoding translates each
occurrence of a source constructor in place.

Write the target symbols as `0`, `L` and `R`. A source constructor becomes
`L(key, stack)` or `R(key, stack)` according to its colour.

* A key has the form `R(0, bits)`. Each low-order bit puts `L(0, tail)`
  or `R(0, tail)` on the right spine. The empty bitstring is `0`.
* The arguments form a stack with `0` at its base. Each cell is
  `L(rest, argument)`. Every argument remains a separate subtree.

The first child of any encoded slot is a key. No stack cell, digit or key
has a key as its first child. A generated pair therefore has to match
every key digit and stack cell until it reaches an argument. This also
handles malformed data. At a shared constructor the decoder either
recognizes the same source node on both sides or returns its fallback
constant on both. At a slot it recovers the original slot pair.
Coiteration on the finite descendant set keeps the result rational.

`packed_premise` and `packed_conclusion` bound the size after translation
and packing. For a coordinate cover of length `n`, let
`d = floor(log2(5 + 384 n)) + 1`. An input list with `w` written term
occurrences gives one equation with at most `(2 d + 6) w + 2` occurrences.
This counts syntax relative to the monitor rows before alphabet
translation. It gives neither a running-time bound nor an answer-size
bound.

`Controls` checks both outcomes of the ground conflict example, a key
in place of a full node, and an answer involving two binary recursive
pins. Run `lake build JCA.RationalCode.Compact` from the Lean directory.

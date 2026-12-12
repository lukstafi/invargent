# Compiling the monitor ports

Run `lake build JCA.RationalPins` in `lean/`. The declarations live in
`JCA.RationalTrees.Pins`. See [the monitor proof](../RationalTrees/README.md)
for the meaning of the six kinds of ports.

[Syntax](Syntax.lean) constructs finite terms with an explicit constructor
at each root. The two arguments `stamp` and `exit` pick the coordinates
needed by a stop port. The first compiled row uses `false`, the second
uses `true`. For a flipped monitor the local right side is in the first
row. `pin_pair` proves that evaluating the two terms gives the prescribed
monitor observations, provided the two coordinates on that side carry
the required trace values.

[Heads](Heads.lean) reads the local orientation from the first root.
The two roots always differ. [Distinct](Distinct.lean) recovers the
monitor and port from the two roots and the first child on the local
right, independently of all stamp and exit values. [Separate](Separate.lean)
proves that at least one observed root is outside the original alphabet.
This excludes both pairs of old finite values and pairs carrying an
atom through the original fork constructor.

[Rosters](Rosters.lean) enumerates all 248 ports, four monitors per
coordinate and 992 monitor slots per coordinate. A roster of length
`n` gives `5 + 384n` symbol entries before the separate fixed-alphabet
encoding.

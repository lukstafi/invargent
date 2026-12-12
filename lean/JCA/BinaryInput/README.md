# Four binary equations on a bit stream

Run `lake build JCA.BinaryInput` in `lean/`. The alphabet consists of
one constant `a` and one binary constructor `f`. The [codec](Codec.lean)
writes a public roster of size `n`, then eight finite terms. Each row
writes the two sides of the premise, then the two sides of the conclusion.
The first row is `false`, the second `true`.

| Field | Bits |
|---|---|
| Roster size n | n ones followed by zero |
| Variable i | zero, then i ones followed by zero, with i < n |
| Constant a | 10 |
| Fork f(x,y) | 11 followed by x and y in that order |

[Terms](Terms.lean) gives the prefix parser and its proof for arbitrary
suffixes. `decode_iff` proves that exact decoding succeeds precisely on
the encoding of the returned question. Both extra bits and a proper
truncation of any valid input fail. [Size](Size.lean) counts every variable
and constructor occurrence in the eight terms. For `N` occurrences the
exact bit length is `n + 1 + 2N` plus the sum of the variable indices.
The length is at most `(n + N + 2)²`.

[Check](Check.lean) passes the decoded question to the bounded
[rational answer search](../RationalSearch/README.md). `seek_sound`
certifies the returned input and answer equation. `accept_iff` says that
some stage accepts exactly when the bits encode a positive question.

The [controls](Controls.lean) share the same first row, which activates
at `x = a`. The second activates at `x = f(x,x)`, the infinite tree of
forks. The positive case repeats this equation as its conclusion.
The negative case concludes `x = a` instead. Running these expressions
from Lean yields `true` and `false`, respectively.

```lean
import JCA.BinaryInput
open JCA.BinaryInput
#eval accept Controls.yes 1
#eval accept Controls.no 1
```

| Input | Header | First row | Second row |
|---|---|---|---|
| Positive | 10 | 0010 0010 | 00110000 00110000 |
| Negative | 10 | 0010 0010 | 00110000 0010 |

The theorem `Controls.rejects` rules out the negative case at every bound.
In general a failed bounded search leaves the question open.

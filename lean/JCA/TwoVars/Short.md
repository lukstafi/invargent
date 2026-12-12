# Two rigid equations with one repeated variable

Run `lake build JCA.TwoVars.Short` from the `lean` directory.
[Short.form](Short.lean) gives the exact goals

```text
E₀ ⊢ Y = f(X,X)
E₁ ⊢ Y = f(c,f(Gw,X))
```

Here E₀ and E₁ contain only ground equations. The two variables receive
a common ground substitution. A machine fixes both hypothesis sets and
the acceptance constant c. The input word w occurs only in the ground
term Gw. It encodes the initial configuration with the first hue.
[Short.halting](Short.lean) proves the system has a solution exactly when
the machine halts on w. [Short.undecidable](Short.lean) applies the
[code-word diagonal argument](../Turing/README.md).

## Reading a solution

Read each substituted variable modulo the corresponding congruence.
Call the two readings of X the trees t and u. A pair of readings is
*linked* if it comes from one ground term. Thus t and u are linked.
The two readings of Y impose two further requirements.

* The tree t must pass the finite-state test. A link from t to c
  witnesses this requirement.
* There must also be a link from t to `f(Gw,u)`.

[ShortSystem.lean](ShortSystem.lean) extracts both links. If the
duplicated reading in `f(X,X)` collapses to a marker, the opposite
reading cannot start with c. Otherwise the fork on the left exposes
both children of Y. The prescribed right side also stays a fork because
Gw has a pure output alphabet. Thus no guard is needed.

A genuine run supplies the links. Each cell describes one transition.
One image lists the source configurations followed by the final
configuration. The other lists the target configurations. Prepending
the initial configuration to the second list gives the first list.
The [parser](Parser.lean) recognizes these cells in a sequence of
three repeating hues ending with an explicit terminal.

## Why the two links cannot cheat

A single test permits a precomputed state as a literal. A single
image can also choose between the two emitters independently at
each leaf. The proof uses adjacent cells to remove both freedoms.

[ShortLink.lean](ShortLink.lean) handles a whole subtree collapsing
to a single check state. It must be the state already assigned by the
test. The two readings that share a list tail belong to successive
hues. A collapsed tail would therefore have to report two different
states. [ShortTape.lean](ShortTape.lean) rules this out.

At a column of hue i, literal inputs and computed states retain i.
Actual output leaves can have hue i or its successor.
[ShortPalette.lean](ShortPalette.lean) intersects that set with the
next column's possibilities. The only common symbols are actual output
leaves of the successor hue. With two cyclic hues both output choices
would survive this intersection.

The first column's source is fixed by Gw. Its shared target is now
pure by the intersection. Pure outputs rule out precomputed states on
the source side. The parser recovers a genuine transition and the
hues fix every emitter choice. [ShortTrace.lean](ShortTrace.lean)
repeats the argument on the suffix. At the terminal, the prescribed
configuration must be the designated goal.

# Numbering guarded word equations

[`JCA.GuardRun.compiled`](Compile.lean) takes a CNF, a list of equations
guarded by individual literals, and an unconditional word system. With
two distinct letters for the switches, the ordinary numbered output is
solvable exactly when some Boolean assignment and word substitution
satisfy those three inputs.

Let w count clauses, literal occurrences, guards, unconditional equations
and all symbols in the guarded and unconditional word expressions.
The [compiler](Compile.lean) uses at most **12,000 (w + 1)² ticks**.
The output needs at most **73w cells**, counting namespace entries,
equations and symbol occurrences. The namespace may have unused positions.

* `packedRun a b cs gs es` computes the index bound and the system in
  one dependent pair. Its fields `.result`, `.ticks`, `.correct` and
  `.bound` support composition with a metered front end.
* `compile a b cs gs es` gives the system directly. Its result equals
  `Words.number (Words.guardSystem a b cs gs es)`. This agreement holds
  also when the letters coincide. The solvability equivalence needs
  distinct letters.

## Why structural comparison stays affordable

A slack name stores a whole clause. Two other kinds of names store
both expressions of a guard. [Their aggregate weight](Weight.lean)
charges every occurrence for its tag and every symbol it carries.
A clause payload occurs once. Each guard payload occurs twelve times.
The whole pool weighs at most 26w.

[Comparison](Comparison.lean) scans the payloads, with cost charged to
the name in the pool. [Lookup](Lookup.lean) stops at the first match.
Even a failed lookup costs at most ten times the pool weight plus one.
[Numbering](Number.lean) builds the pool once. There are at most 32w
symbol positions at which it might search.

The [switch builder](Switch.lean) charges for constructing each template,
including list cells. [Generation](System.lean) also charges for appends
and scans. The [meter](../DAG/Meter.lean) treats equality of individual
letters, word unknowns and Boolean names as constant work. A bounded
tag or pair comparison and an index operation also take constant work.
A constructor can refer to an existing immutable list without copying
it. The theorem counts operations of this implementation. It leaves
machine instructions, allocation, the bit cost of indices and the cost
of finding a word solution outside the model.

## Replay

From the Lean project directory, run

```sh
lake build JCA.GuardRun
lake env lean --stdin <<'LEAN'
import JCA.GuardRun
open JCA.GuardRun JCA.GuardRun.Controls
#eval ((run true).ticks, (run false).ticks)
#eval ((run false).result.length, lookup.result, lookup.ticks)
#eval (duplicate.result.1, cells duplicate.result, duplicate.ticks)
LEAN
```

[The first two tests](Controls.lean) enable and disable the equation
that equates one letter with the empty word. Lean proves the first
output unsolvable and the second solvable. They cost 1,787 and 1,932
ticks. The second has 13 equations. Looking past a name with the right
guard but the wrong side finds index 1 in 35 ticks. The final test
checks duplicate clauses, duplicate guards and an original word unknown.
Its output uses 70 namespace entries and 197 cells in total. The run
costs 5,120 ticks.

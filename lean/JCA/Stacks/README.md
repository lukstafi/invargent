# From two stacks to three counters

Build with `lake build JCA.Stacks` from `lean/`. The source [machine](Machine.lean)
has a finite edge list. Each edge selects one stack and can push, pop a
specified letter, check emptiness or do nothing. The head is the top.
The [target](../Counter/Machine.lean) can move several counters on one edge.

[reduction](Reduction.lean) proves exact reachability in both directions,
including nondeterministic programs and nonempty endpoints. For an alphabet
cover `letters`, choose `c := Codec.ofCover letters`. For a state cover `qs`,
`states c M qs` covers the compiled control states. Both covers may repeat
elements. [Size](Size.lean) counts the emitted states and edges. For radix
`b`, `m` source commands and `r` pushes or pops the program has
`2*m + r*(2*b+5)` edges. The state cover adds `m*(2*b+4)` entries.

## Why the simulation works

[Codec](Codec.lean) gives every symbol a distinct nonzero digit below
the radix. The empty stack has code zero. A push on code `u` produces
`b*u+d`. [Multiply](Multiply.lean) drains the active counter into the
third one, restores `b` units per saved unit and adds the digit. A pop
traverses the same edges backwards. The [conserved value](Block.lean)
forces every successful pop to return exactly the requested letter and
tail. At each public state [boundary](Reduction.lean) recovers reachable
source stacks and an empty scratch register.

## Time and space

[exact_counts](Account.lean) preserves both the number of commands and
the number of counter transitions. A stay or empty check costs two steps.
A push or pop costs `(b+3)*u+d+4`, where `u` encodes the shorter stack.
[estimates](Estimates.lean) bounds each register strictly below
`b^(h+n)` for `n` commands starting at maximum stack height `h`.
For `b > 1`, [geometric](Budget.lean) gives the worst-case step budget

```text
(b+3) * (b^(h+n) - b^h) / (b-1)
```

With radix one the alphabet is empty and the budget is `2*n`.
Whenever the maximal digit is available, [exact_worst](Maximal.lean)
forces the whole budget with a single push loop. The final register
also attains `b^(h+n)-1`. These bounds count machine transitions and
register values. Writing a large initial code in unary can itself
take exponential space in the number of stack symbols.

## Controls

[Replay](Replay.lean) verifies lists of zero-based instruction indices.
[Scratch](Scratch.lean) checks a 15-step transfer. Removing both boundary
tests lets a pop leave one unit in the scratch counter and the next push
credit it to the other stack. [Private](Private.lean) shows how sharing
control states across commands lets a self-loop evade an empty test.
For each fault the original compiler rejects the target at every length.

Run these checks with `lake env lean --stdin` after building.

```lean
import JCA.Stacks
open JCA.Stacks

#check reduction
#check exact_counts
#check Scratch.counterexample
#check Private.counterexample
example : budget 2 0 10 = 5115 := by decide +kernel
example : (Codec.indexed 2).pack [0,1] = 7 := by decide +kernel
example : (Codec.indexed 0).pack [] = 0 := by decide +kernel
```

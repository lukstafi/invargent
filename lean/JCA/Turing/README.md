# Turing halting, two stacks and self-codes

Build `JCA.Turing` with Lake in the `lean` directory. The main theorem
[reduction](Reduction.lean) states

```lean
Stacks.Run (compile M qs alphabet) (start M w) goal ↔ M.Halts w
```

The word w affects only the right stack of the starting configuration.
The edges, the state cover and the goal are fixed for M. This separates
the machine from its input in the [rigid equation reduction](../Halting/Rigid.lean).

## Tape and stack conventions

[Machine.lean](Machine.lean) uses a deterministic instruction table.
Each entry gives a new state, a symbol to write and one move left, right
or in place. A missing entry halts. Tape addresses range over the
integers. The initial head is at zero. The word begins there, with blanks
everywhere else. The alphabet and states have finite covers for the
compiler. Neither cover needs to be duplicate-free.

[Window.lean](Window.lean) relates that tape to two finite lists.
The left list starts with the nearest cell to the left. The right list
starts at the head. Both continue with implicit blanks. The invariant
checks **every** address, including those outside the represented
interval. It allows explicit blanks at the ends of either list.

[Command.lean](Command.lean) implements a pop with an empty branch and
a push using the primitive edges of [two stacks](../Stacks/Machine.lean).
[Compiler.lean](Compiler.lean) first reads and removes the right top.
An empty read supplies a blank. It then executes the instruction.

| Move | Remaining operations | Edges including the read |
| --- | --- | --- |
| Right | Push the written symbol on the left | 2 |
| Stay | Push it back on the right | 2 |
| Left | Push it back on the right, read the left top, push that symbol on the right | 4 |

A missing instruction sends the machine to cleanup. It pops the two
stacks with an empty test after each and enters a single terminal state.
The designated goal requires both empty stacks. [Paths.lean](Paths.lean)
constructs each of these paths. Conversely, the program is deterministic
and the goal has no outgoing edge. Thus every path to the goal must
include a complete first instruction or the entire cleanup. Removing
that prefix proves the converse by induction on path length.

## Exact sizes and sharp durations

Let q and a count entries in the state and alphabet covers. Let t count
defined instructions in the q by a table, including repetitions.
[Size.lean](Size.lean) counts the generated program.

* The control cover has `3 + q(2+2a)` entries.
* The edge list has `2(a+1) + q(3a+2) + t` entries.

For a machine that executes n instructions on a word of length m, the
unique path length k to the goal satisfies

```text
2n + max(1,m) + 2 ≤ k ≤ 5n + max(1,m) + 2.
```

[Time.lean](Time.lean) counts the represented interval including the
current cell. Each instruction preserves that interval or extends it
by one. The final read and the remaining pops cost one edge per cell.
The empty tests cost two more. [Sharp.lean](Sharp.lean) attains each
endpoint at every n and m. One family stays in place. The other moves
left on every instruction. The bounds count abstract edges, including
cleanup. They do not estimate the runtime of a Lean evaluator.

## Which undecidability claim is proved?

[Program.lean](Program.lean) numbers the machine states and symbols.
Public inputs are binary words. Zero is the blank and the two letters
use symbols one and two. The machine may have any finite number of extra
work symbols. Its code contains two size parameters, the initial state
and the whole transition table in row order. Integers use unary fields
with a terminating zero. [Decode.lean](Decode.lean) proves the executable
decoder succeeds exactly on these encodings.

For a program p, `p.Self` means p halts on its own binary code.
A [decider](Decision.lean) carries a Boolean verdict for each state.
It reads that verdict only on encountering a missing instruction.

* [no_complement](Diagonal.lean) rules out any program that halts on
  the code of p exactly when p fails to halt on that code. Apply the
  specification to the proposed recognizer itself.
* [no_decider](Diagonal.lean) rules out a decider that halts on every
  valid code and reports self-halting correctly. Replace each true
  exit by an idle loop. The modified machine would recognize the
  complement. Neither result requires a promise on malformed words.
* Given a construction `make` and question `yes` with
  `yes (make p) ↔ p.Self`, [undecidable](Language.lean) rules out a
  machine solving the corresponding binary language on all words.
  This language decodes the word, rejects malformed codes and asks
  `yes` of the constructed instance. [certificate](Simulation.lean)
  gives an executable positive test with a natural number witness.
  Its witness bounds the number of instructions of p.

The input to the excluded machine is a **program code**. The theorem
applies to a pipeline that performs preprocessing and decides the
resulting instance. [pipeline](Diagonal.lean) makes the condition on a
standalone solver explicit. If it is correct on an instance encoding,
the composition of code translation, encoding and solving cannot be
realized by a decider on the original code words. To transfer the
conclusion to an independent encoding of arbitrary target instances
requires a machine-level implementation or closure argument for the
preprocessing. The diagonal proof does not assume such an argument.

## Executable controls

[Controls.lean](Controls.lean) visits both sides of the initial tape
boundary, overwrites two symbols and checks both writes. One version
halts after four instructions on every word. Changing the expected
symbol in the last test makes it loop on every word. The two compiled
edge lists accept and reject, respectively.

```lean
import JCA.Turing
open JCA.Turing JCA.Turing.Diagonal JCA.Turing.Controls

#eval check (bounce 1).encode 3    -- false
#eval check (bounce 1).encode 4    -- true
#eval check (bounce 2).encode 1000 -- false

#eval (states (bounce 1).statesCover (bounce 1).alphabet).items.length -- 63
#eval (compile (bounce 1).machine (bounce 1).statesCover (bounce 1).alphabet).length -- 117
#eval check [false,false,false,false,false,false] 0       -- true
#eval check [false,false,false,false,false,false,true] 0  -- false
```

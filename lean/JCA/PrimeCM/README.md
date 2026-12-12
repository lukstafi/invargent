# Turing halting to CM2 termination

Build with `lake build JCA.PrimeCM` from `lean/`.

[Target](Target.lean) proves `JCA.PrimeCM.turing M qs letters w` for
a deterministic tape machine over finite states and letters with decidable
equality. The lists `qs` and `letters` cover the two types. The same CM2
instruction list and entry address serve every input word. Only the left
counter changes. It starts at `3^pack(w)`, where the first letter is the
low digit of a base-`(letters.items.length+1)` numeral with nonzero digits.
The right counter starts at zero. The theorem `self_iff` specializes the
translation to the diagonal program applied to its own code.

1. [Tape](Tape.lean) stores the tape as two stack numerals and uses
   the third register for transfer. Quotient and remainder determine
   a pop deterministically. The empty stack supplies a blank.
2. [Reduction](Reduction.lean) represents registers `a,b,c` by
   `2^a * 3^b * 5^c`. [Multiply](Multiply.lean) increments an exponent.
   [Divide](Divide.lean) keeps the remainder in finite control. An exact
   division commits the decrement. Otherwise the machine restores the
   original number and takes the zero branch.
3. [Assembler](Assembler.lean) assigns three CM2 instructions to each
   control state. An increment followed by a successful decrement jumps
   without changing either register. A halt jumps beyond the code.

Each simulated transition consumes at least one target step. A finite
target run therefore gives a finite source run. The theorem concerns
termination of deterministic programs. It does not assume a way to
choose among nondeterministic edges or bound the size of the numerals.

To inspect the interface, run `lake env lean --stdin` with this input.

```lean
import JCA.PrimeCM
open JCA.PrimeCM
#check turing
#check registers
#check self_iff
#print axioms self_iff
```

# Checking a computation with three rigid equations

Fix a finite [two-stack machine](../Stacks/Machine.lean). Each edge changes
state and chooses one stack. It can push a given letter, pop that letter,
test for the empty stack or leave it alone. The head of a list is its top.
The other stack stays unchanged.

[reduction](Rigid.lean) takes an initial configuration x and a final
configuration z. It produces three rigid equations on two variables over
one binary symbol and constants. All hypotheses are ground. A common
substitution exists precisely when a finite run takes x to z.

## Read a transition twice

Write a stack with its top at the innermost leaf. For example, a on top
of b becomes `F(b,F(a,⊥))`. To describe a push of c, replace ⊥ with the
marker push(c). A pop reverses the roles of the two readings.

| Marker | First reading | Second reading | Legal surroundings |
| --- | --- | --- | --- |
| stay | ⊥ | ⊥ | Any stack |
| push(c) | ⊥ | F(c,⊥) | Any stack |
| pop(c) | F(c,⊥) | ⊥ | Any stack |
| empty | ⊥ | ⊥ | No letters above the marker |

Thus the same outer tree records every untouched letter of the stack.
[Words.lean](Words.lean) defines the two readings. A configuration is a
triple of state and stacks, grouped to the left. In a transition record,
an edge number replaces the state. Reading that number gives the source
or the target state. The selected stack carries the edge operation and
the other carries stay.

For each reading, put the equation between each leaf and its image in
the hypotheses. The images contain no markers. [Projection.equates_iff](Projection.lean)
shows that congruence is exactly equality after reading. Every conversion
preserves the image and each term converts to its own image.

## From transitions to a run

The first variable T holds a list of transition records, ending in a
special leaf. Its first reading appends z as one last configuration and
its second reading ends the list. The second variable U holds an unmarked
tree. Let p and q be the first and second readings.

* A [bottom-up automaton](Parse.lean) checks F(T,U). It checks the
  operations against the edge number, including which stack stays put.
  A marker for an empty test cannot occur below a letter. It checks
  enough of U to ensure p(U) = q(U). The [tree test](../TreeTest/README.md)
  implements this as one rigid equation over the original symbols.
* The second equation reads p(T) = F(x,p(U)).
* The third reads q(T) = q(U).

Suppose T has k records. The left sides of the last two equations read
the k sources followed by z and the k targets, respectively. The common
tail forces the first source to equal x and every target to equal the
next source, with last target z. For k = 0 the same check gives x = z.
[Meaning.lean](Meaning.lean) and [Sound.lean](Sound.lean) prove the
argument directly by induction, allowing arbitrary trees for both
variables. [Write.lean](Write.lean) constructs the two trees from a run.

## A fixed system for all inputs

Start in state p with the left stack empty and the input w on the
right. Use a third variable for that stack in x. [fixed_iff](Uniform.lean)
fixes the machine, p and z. Every word enters as the prescribed value
of this one variable. Its code is injective and has 2|w|+1 nodes.
[Table.lean](Table.lean) counts the alphabet and state rosters.
The construction uses no extra constants for unchecked automaton states.

The [Turing reduction](../Halting/README.md) supplies the machine and
connects this system to both tree answers and match typing.

```sh
cd lean
lake build JCA.StackLog
```

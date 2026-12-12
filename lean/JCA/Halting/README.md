# From a machine to two implications and a match

Start with a deterministic [tape machine](../Turing/README.md) M.
A missing instruction halts. Fix finite lists covering the states and
alphabet. The lists can contain duplicates. Each theorem below holds
for every input word w, including the empty word.

## Three rigid equations

[rigid_iff](Rigid.lean) composes the tape simulation with the
[two-stack log](../StackLog/README.md). The first equation checks the
log. Two projections of its transition records give consecutive
configurations. The other two equations compare their lists with a
shift of one. All three sets of hypotheses are ground. Two variables
hold the log and its common tail.

[uniform](Rigid.lean) fixes the *entire* system. A third variable holds
the starting stack. Prescribing its value to be the code of w asks
whether M halts on w. Different words have different codes. A word of
length n takes exactly 2n+1 nodes. This is the interface for the
[fixed program construction](../Programs/README.md).

Two other paths through the proof library use the same idea.

* [Counter.reduction](../Counter/Reduction.lean) checks finite runs of
  three counters with unary contents. The [stack compiler](../Stacks/README.md)
  simulates two stacks in three counters. A unary stack number can be
  exponentially long.
* [Two rigid equations](../FixedAlias/README.md) suffice by combining
  the test and both projections. The construction retains two variables
  and needs only one constant and a binary symbol.

## Two rows over trees

[Trees.lean](Trees.lean) gives the following equivalences with halting.
Each row has one premise equation and one conclusion equation.

| Theorem | Trees and signature |
| --- | --- |
| `finite` | Finite trees, one constant and one binary symbol |
| `rational`, `infinite` | Rational or arbitrary trees, the same signature |
| `branching`, `unrestricted` | The latter two semantics on a signature with a constant and a branching symbol |
| `search` | A finite search stage returns an answer to the monitored instance |

The finite case uses the [original construction](../Chains/README.md).
The other cases share a [different pair of rows](../RationalWire/README.md)
whose monitors force a finite witness where the finite proof needs one.

[Numbered.Pairs](../Numbered/Pairs.lean) numbers the public names.
[Numbered.Bits](../Numbered/Bits.lean) writes concrete bitstrings,
checks the equivalences for programs run on their own codes and applies
the [diagonal argument](../Turing/README.md). For the monitored question,
[BinaryInput](../BinaryInput/README.md) supplies the parser and search.
`Numbered.halts_iff` means that some search stage accepts the written
question exactly when the source program halts on its code.
The excluded decider receives the program code. The proof does not
compile all of the preprocessing into tape instructions.

## One varying ground subtree in a program

[Programs.lean](Programs.lean) places the stack code in one conclusion
or, alternatively, in one premise. Each placement uses a fixed context
for M. For the translated two-clause match, `inhabits` equates halting
with existence of a live typing in the InvarGenT core.
[Location.lean](Location.lean) fixes both producers and every consumer
index except one. In the remaining index, a fixed path leads to the
ground subtree for w. The index determines the original word.

Build from the repository root.

```sh
cd lean
lake build JCA.Halting JCA.Numbered
```

# Testing trees with one rigid equation

Run `lake build JCA.TreeTest` from the `lean` directory. The entry
point for a single test is [Machine.test_iff](Test.lean#L62).

```lean
(M.test a t).Holds d ↔ M.eval (Chains.value d t) = a
```

A [machine](Base.lean) assigns a state to each constant and combines
the two child states at a fork. It carries finite enumerations of
constants and states. Generating a test requires decidable equality on
states. The input `t` may contain variables. The substitution `d`
assigns arbitrary ground trees over the original constants to them.

## Why a substitution cannot forge a state

Adding one fresh constant per state would let a substitution use
the accepting state directly. Instead [the table](Table.lean) stores
one actual ground tree for each reachable state. The state tags are
internal to the computation. No tag enters the signature.

A round considers all leaves and all forks of two stored trees.
The first candidate for each new state becomes its representative.
Old representatives take priority. [Projecting the table](Reachable.lean#L22)
onto its tags gives finite saturation, so the length of the state
enumeration bounds the number of rounds. The implementation also
[stops early](Table.lean#L138) when the tags stabilize.

Each candidate from the final round gets a ground equation to its
representative. Evaluation respects all equations. Conversely, one can
replace the children of any fork by their representatives and then use
the corresponding equation at the root. Thus [Machine.equates_iff](Rules.lean#L53)
characterizes the entire generated congruence.

```lean
Chains.Equates M.rules u v ↔ M.eval u = M.eval v
```

[Machine.compare](Test.lean#L45) applies this result to two open terms.
A state test compares the input to a ground representative. For an
unreachable state the test uses no hypotheses and asks that a tree
equal a fork with itself as a child. No finite tree passes.

## Shared substitutions and size

[Goal.system](System.lean) mixes tests, comparisons and other rigid
goals. Each goal retains its own ground equations. A single substitution
must satisfy all of them. For a [family of state tests](Family.lean),
the state type can depend on the goal index.
[Family.reduction](Family.lean#L47) composes the tests with the
[two-implication construction](../Chains/README.md). This step requires
a base constant and decidable equality on goal indices and constants.

Let `s` and `c` be the lengths of the state and constant
enumerations, counting repetitions. There are at most
[`c + s²` equations](Sharing.lean#L77). All their sides fit in a
shared table of at most `s + c + s²` trees closed under taking children.
The key [sharing property](Sharing.lean#L37) is that every child of a
stored witness is itself stored.

For an input with `t` written nodes,
[Machine.testInput](Bounds.lean#L49) supplies a local bound
`s + c + s² + t + 1`. [Goal.bundle](Bundle.lean#L39) joins the tables.
[Family.output](Family.lean#L53) bounds the size of a circuit for all
eight term occurrences in the two binary implications. These bounds
concern shared representations. They do not bound the size of fully
expanded witnesses by a polynomial or certify a running time.

[Controls](Controls.lean) computes a table with a repeated and an
unreachable state, checks the synthesized rules and exercises both
outcomes of the binary reduction. The conflicting pair of goals each
has a solution when considered alone.

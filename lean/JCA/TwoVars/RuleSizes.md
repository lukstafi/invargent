# Written sizes of the rigid reductions

Run `lake build JCA.FixedAlias.RuleBound JCA.TinyRigid.RuleControls` from
the `lean` directory. [System.writtenSize](../Chains/Input.lean) counts
one unit per goal, constant, variable and hypothesis in the enumerations.
It also counts every node in the four open terms and on both sides of
each ground hypothesis. Repeated subtrees count every time they occur.
The measure gives each symbol one unit regardless of the length of
its name.

## From eight variables to two

Let `c` count the machine's input constants and `s` its states.
Let `V` be the total number of nodes in both views of all constants.
The covers may contain duplicate entries. Write `t` for the number
of nodes in the input tree. The four columns of term sizes are in
equation order. The totals are for the signatures before conversion
to one constant.

| Construction | Left 0 | Right 0 | Left 1 | Right 1 | Total written size |
|---|---:|---:|---:|---:|---|
| [Eight variables](../TwoRigid/RuleSystem.lean) | 33 | 33 | 33 | 38 + t | 172 + t + 57c + 2s + 10s² + V |
| [Five variables](../TwoRigid/RuleSmaller.lean) | 21 | 21 | 21 | 26 + t | 121 + t + 57c + 2s + 10s² + V |
| [Four variables](../TwoRigid/RuleSmaller.lean) | 17 | 19 | 17 | 24 + t | 108 + t + 57c + 2s + 10s² + V |
| [Two variables](RuleSystem.lean) | 1 | 21 | 1 | 22 + t | 74 + t + 60c + 2s + 10s² + V |
| [Two without guards](RuleShort.lean) | 1 | 3 | 1 | 4 + t | 38 + t + 60c + 2s + 10s² + V |
| [Two with fewer rules](RuleLean.lean) | 1 | 3 | 1 | 4 + t | 18 + t + 24c + 2s + 5s² + V |

The first three systems use the same [ground hypotheses](../TwoRigid/RuleList.lean).
The lists contain `8c + 4` and `8c + 2s²` equations. The two-variable
construction adds [one equation per constant](RuleList.lean) to the
second list. Each adds two leaves and one hypothesis to the total.
The last row instead uses the [smaller lists](ShortLeanRules.lean) of
`2c` and `3c + s²` equations. This saves `20 + 36c + 5s²` units over
the preceding row.

The rows use different automata for the halting reduction.
[Three colours](RulePalette.lean) replace an original parser with
`c` constants and `s` states by one with `3(c+1)` constants and
`4+3s` states. For the same Turing machine and input, the guarded
two-variable system uses [exactly](RuleComparison.lean)
`286 + 127c + 244s + 80s² + 8a` more units than the eight-variable
system, where `a` is the tape alphabet length and `c,s` refer to
the original parser. The difference is independent of the input.

## From a machine to a bound

[RuleStacks](RuleStacks.lean) counts the states and constants from the
finite stack program. [RuleTuring](RuleTuring.lean) uses the
[compiler counts](../Turing/Size.lean) to give the exact total
`TwoVars.size q a d n` for the guarded construction. Here `q` and
`a` are the machine state and tape alphabet cover lengths, `d`
counts defined transitions and `n` is the input length. Substituting
`q*a` for `d` gives the polynomial upper bound `TwoVars.bound q a n`.
Each input symbol adds two nodes. Removing the guards saves exactly
36 nodes. The unguarded instance has `14 + 2n` open nodes in total.

## One constant

[RigidCode.written_bound](../RigidCode/RuleSize.lean) applies to every
finite source system with a nonempty constant cover of length `k`.
A fork costs five nodes plus its children, a variable costs one, and
a constant with index `j` costs `2j+7`. The entire encoded system
therefore costs at most `2k+5` times its source size.

[question_bound](../RigidCode/RuleBound.lean) applies this result to
the guarded two-variable reduction. Its polynomial bound is affine
in the input length for fixed machine covers.
[input_exact](../RigidCode/RuleInput.lean) gives the actual increment
over the empty word. Each symbol contributes `12 + 2j` nodes, where
`j` is the index of its painted output constant. Equal-length words
can therefore have different encoded sizes.

## The specialized one-constant compiler

[TinyRigid](../TinyRigid/RuleSize.lean) preserves forks and codes a
constant with index `j` in `2j+5` nodes. For a ground tree of `t` nodes,
the saving relative to the general encoding is exactly `3t−1` nodes.
The initial configuration has `5 + 2n` nodes, so the specialized
[input code](../TinyRigid/RuleInput.lean) saves `14 + 6n` nodes.

Each symbol adds `6 + 2j` nodes to the [stream](../TinyRigid/Stream.lean).
[TinyRigid.target_exact](../TinyRigid/RuleInput.lean) proves the same
increment for the entire instance. The header and both lists of
hypotheses are independent of the word. For this compiler the factor
is at most `2k+3` on a source with `k` constants.
[TinyRigid.target_bound](../TinyRigid/RuleBound.lean) proves that
`RigidCode.bound q a n` also bounds the reduction with fewer rules.

[The first-symbol machine](../TinyRigid/RuleControls.lean) illustrates the
dependence on the marker index. For a word of length `n` with `h` true
bits the specialized target costs exactly `1986n + 2h` units above the
empty-word instance. Lean checks both rates by kernel reduction.

## One fixed ground hypothesis

[FixedAlias](../FixedAlias/Reduction.lean) uses `f(f(a,a),a) = a` as
the entire first hypothesis list. Its six nodes and one list entry
are independent of the machine. The other list contains `3c + s²`
equations, with `c,s` from the three-colour parser. The control bits
of the three ports fit within the [ordinary marker size bound](../FixedAlias/RuleSize.lean)
because a port needs only the index of its token.

[FixedAlias.target_exact](../FixedAlias/RuleInput.lean) gives the exact
increment over the empty word. A symbol with output index `j` adds
`8 + 2j` nodes. The header costs two more nodes than in TinyRigid.
The input tree costs `6 + 2n` more nodes than in TinyRigid and
`8 + 4n` fewer than in the general compiler.

[FixedAlias.measure](../FixedAlias/RuleMeasure.lean) computes the full
written size from the two machine covers, transitions, views and word.
It avoids building the unary trees. The transition sum visits every
state pair and looks up indices in lists, so even a small machine can
take time in the Lean interpreter. For repeated words, compute
`emptyCost` once and add the sum of the letter costs.
[FixedAlias.target_bound](../FixedAlias/RuleBound.lean) proves the same
polynomial upper bound `RigidCode.bound q a n`.

These results concern written representation size. They do not bound
execution time, the size of a solving substitution or the length of
a halting run.

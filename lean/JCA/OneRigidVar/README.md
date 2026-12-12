# One variable in simultaneous rigid equations

Run `lake build JCA.OneRigidVar` from `lean`. The input is a
`Chains.System I C Unit` with finite covers of the goal indices and
constants, a base constant and decidable equality on constants. Each
goal has its own ground hypotheses. The single variable may occur
arbitrarily often on either side. The substitution ranges over finite
binary trees over the same constants.

## Solving and recognizing

[Solver](Solver.lean) provides the executable `solve P : Option (Data C)`
and `decideSolves P`. Its correctness theorems are

```lean
solve_iff P   : (solve P).isSome ↔ ∃ d, P.Solves d
solve_sound P : solve P = some t → P.Solves (fun _ => t)
recognize_iff P t : (recognize P).accepts t ↔ P.Solves (fun _ => t)
```

For a single goal, [the finite congruence table](../RigidBits/Congruence.lean)
covers the hypotheses and both sides instantiated at the base constant.
[Outside](Outside.lean) proves that every other class has a free root.
A fork with an outside child remains outside. Its weight counts the free
forks above the tabulated classes. A proper context containing an outside
argument strictly increases that weight.

Consequently any outside solution implies [universal validity](Universal.lean).
Every other goal selects a finite union of its own tabulated classes.
[Test](Test.lean) compares the two sides at a state. If both values
lie outside, it descends through matching forks. A variable there can
match only another variable. [Recognizer](Recognizer.lean) forms the
product and searches the [reachable states](../TreeTest/Reachable.lean)
for an accepting representative.

## Exact expressive power

[Collapse](Collapse.lean) proves `regular_iff` and `linear_iff`. Every
regular tree language over this signature has a single rigid equation
of the form `fork A X = fork B X` with distinct ground anchors.
`collapse_iff P d` preserves every solution of the simultaneous system.

[Anchor](Anchor.lean) picks a representative of maximum left depth.
Its state never occurs at the left child of a representative, by closure
and uniqueness. [Converse](Converse.lean) adds one bit to each state.
At a fork it takes the exclusive or of two bits. The first tests whether
the left state is the chosen state. The second passes the left child's
bit when the right state rejects. All representatives have bit zero.
Pairing the chosen tree with itself gives bit one. This pair and its
ordinary representative supply the anchors. The two wrappers agree
exactly when the right argument is accepted. With s states and c
constants this uses at most c + (2s)² ground equations.
[Size](Size.lean) supplies a shared input certificate.

## Bounds and examples

For shared input width k and m listed goals, [solve_shared](Shared.lean)
covers the returned witness by a child-closed table of at most
(2k+1)ᵐ terms. The executable solver builds tables from written
occurrences. The shared size bound makes no running-time claim.

Two families use just one constant, n linear goals and cubic shared
input width.

* [Marks](Marks.lean) reads marks from the right spine. Prefixing every
  mark except one distinguishes all 2ⁿ subsets. [Separation](Separation.lean)
  proves that any equivalent m-goal system of width k needs
  (2k+1)ᵐ ≥ 2ⁿ. A single goal needs 2k+1 ≥ 2ⁿ, even with nonlinear sides.
* [Counter](Counter.lean) synchronizes bit increments. [Witness](Witness.lean)
  constructs a solution with exactly 2ⁿ−1 right-spine forks. Every
  solution requires at least 2ⁿ shared nodes. Even a satisfiable
  single goal selecting only some solutions needs 2k+1 ≥ 2ⁿ.

[Controls](Controls.lean) checks conflicting pins, cyclic hypotheses,
a free occurs check, repeated variables and a three-bit counter trace.

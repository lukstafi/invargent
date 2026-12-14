# Two rigid goals with one fixed first hypothesis

The [two-equation remark](../../../jca/paper/sections/two.tex) (`rem:two-sreu`) and
[related work](../../../jca/paper/sections/intro.tex) (`sec:intro`) in the FSCD draft
discuss two rigid equations. Fix one constant a and one binary
symbol f. Choose two **finite ground trees** X and Y. The same pair
must satisfy

```text
f(f(a,a),a) = a   ⊢   Y = f(X,X)
              R   ⊢   Y = f(K,f(G,X))
```

Each row uses the least [congruence](../Chains/Source.lean) generated
by its own ground equations. The only input to [Ask](Fixed.lean) is
the finite list R. Even K and G are fixed. Write N₀ = a and
Nᵢ₊₁ = f(a,Nᵢ). Then K = f(N₂,a) and G = f(N₃,a).

## What varies

| Lean theorem | Fixed data | Input |
| --- | --- | --- |
| [stream_iff](Stream.lean) | For each tape machine, both hypothesis sets and the acceptance tree | One subtree in the second goal |
| [ask_iff](Fixed.lean) | Both goals and the first hypothesis for all machines | The second list R, with one subtree changing per word on a fixed machine |
| [Rules.universal](../RigidBits/RuleLanguage.lean) | For each recognized binary language, four bit strings | Fixed ends and a prefix-free two-block code of the reversed word, writing just R |
| [CM.halting](../Flow/CM.lean) | Both goals, first hypothesis and the tail of R for **all** two-counter programs | One subtree encoding both program and starting point |
| [CM.universal](../Flow/Universal.lean) | Both hypothesis sets and the entire first goal for **all** tape programs | One subtree of the second goal encoding program and input |
| [CM.second](../Flow/Universal.lean) | Both goals and every hypothesis except the right side of one equation for **all** tape programs | The same subtree, now in R |

The last two equivalences use [prime powers](../PrimeCM/README.md)
and a fixed five-stack interpreter. Their input trees can be enormous.
For a fixed tape machine the direct [stream](Stream.lean) is injective
and linear in the word length. See [written sizes](../TwoVars/RuleSizes.md).
These are distinct constructions.

[no_list_decider](Fixed.lean) excludes any tape decider on binary
program descriptions that answers the constructed questions.
[no_list_negative](Fixed.lean) excludes even a recognizer for the
negative cases on those descriptions. The [diagonal proof](../Turing/README.md)
specifies its input convention. The [bit language](../RigidBits/README.md)
has a parser, an executable positive search and explicit translations.
Applying the diagonal exclusion to a standalone machine on arbitrary
target bitstrings still uses closure under effective preprocessing.
Lean does not implement that closure theorem here.

## Why the first equation works

The [short reduction](../TwoVars/Short.md) uses three constants for
each record token. One asks the parser to check a transition and two
emit its source and target. The first congruence identifies the three
constants for a token. The second uses them separately.

[Syntax.lean](Syntax.lean) replaces each triple by three trees.
The left child identifies the token. The right child is a pair of bits.
The low bit is a and the high bit is f(f(a,a),a). The first hypothesis
lets a substitution choose different bit pairs at each occurrence of
a token. The second congruence reads those choices.

A substitution can also use any fragment of a code. To rule out
false positives, [Read.lean](Read.lean) assigns every binary tree
a tag and a decoded tree. With two equal children the decoded result
is always a fork, even if the tag says that the tree is a pair of
bits. With a complete code on the left the result is also a fork.
These two facts cover the open occurrences of X in the goals.

[Invariant.lean](Invariant.lean) erases bit values from tags in the
first row. It keeps them in the second. Every congruence step preserves
the corresponding tag and gives a congruence step or equality on
decoded trees. The two rows still use the same decoded X and Y.
[Reduction.lean](Reduction.lean) applies this argument in both
directions. [Move.lean](Move.lean) then gives two previously unused
markers their definitions in R. Decoding the markers recovers the
original goals. Moving both definitions costs 34 units of written size.

## Why six nodes matter

[compare_iff](Small.lean) handles arbitrary goals Y = p(X) and
Y = q(X) over this signature. Suppose every first hypothesis uses
fewer than six nodes across its two sides. If the two sides of each
hypothesis agree literally, substitute p(X) for Y and use the
[one-variable solver](../OneRigidVar/README.md). Otherwise one
hypothesis identifies a and f(a,a), so every ground tree equals a in
the first congruence. Set Y to q(X). The answer is always positive.

This proves a threshold in this family, even with arbitrarily many
smaller first hypotheses. The displayed first hypothesis has exactly
six nodes. The corresponding [bit threshold](../RigidBits/Threshold.lean)
counts the entire first row.

## Replaying the fixed construction

[Flow.Run](../Flow/Run.lean) presents one transition by a regular
language of record trees and two leaf substitutions. A run joins the
target of each record to the next source. [Trace](../Flow/Trace.lean)
checks these joins by painting successive records in three colours.
[CMLog](../CMLog/Run.lean) supplies the records for the
[interpreter](../Repeated/Termination.lean). The compiled tree
determines the whole two-counter input. The proof checks the fixed
table symbolically.

Run from the repository root.

```sh
cd lean
lake build JCA.FixedAlias JCA.Flow
lake env lean --stdin <<'LEAN'
import JCA.Flow
import JCA.FixedAlias
open JCA
#check FixedAlias.ask_iff
#check FixedAlias.compare_iff
#check Flow.CM.universal
#check Flow.CM.second
#print axioms Flow.CM.search
LEAN
```

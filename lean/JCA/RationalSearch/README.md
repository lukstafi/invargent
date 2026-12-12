# Searching for rational equation answers

Run `lake build JCA.RationalSearch` in `lean/`. A two-row instance has
a finite public roster and a finite ranked alphabet with at least two
symbols. Each row has its own activation witness. Both rows use the
same system of equations as their answer. The answer may introduce
private variables.

[Search](Search.lean) proves `JCA.RationalSearch.search_iff`. There is
an answer iff some finite search stage returns one. The executable
`tryStage` in [Visit](Visit.lean) visits the same candidates in the
same order, stopping at the first success.

For the single-equation input format in [RationalWire](../RationalWire/Pack.lean),
[Plain](Plain.lean) proves `plain_iff` over any such alphabet. When
a binary constructor and a constant are available, `packedStage`
returns a single equation as well. [Scan](Scan.lean) gives a bounded
search `scan ss xs L P k` through stages zero to `k` inclusive.
`scan_sound` certifies the returned equation. `eventually_always`
says that a positive instance succeeds for every large enough bound.
A failed bounded search leaves the question open.

## Executable examples

Paste this in Lean after building. [Examples](Examples.lean) checks the
same cases during the build.

```lean
import JCA.RationalSearch
open JCA.RationalSearch JCA.RationalSearch.Examples

#eval (scan letters names L loop 1).map Sigma.fst  -- some 1
#eval (scan letters names L impossible 2).isSome   -- false
#eval fastTest A cycles [⟨x,y⟩]                    -- true
#eval fastTest A cycles [⟨x,z⟩]                    -- false
```

The first answer needs a cycle. Its observation satisfies
`u = f(u,u)`. The second example requires a constant to have a fork
at the root. The theorem `rejected` rules out all answers to it. The
last two examples compare a one-step and a two-step cycle with a
shared free parameter. The cycles agree at every assignment. The
parameter itself need not agree with them.

## How a stage works

1. [RationalMGU](../RationalMGU/README.md) turns any successful answer
   into a finite graph of constructor instructions and parameter reads.
   A first activation supplies its consistency witness. [Number](Number.lean)
   numbers the states and residual parameters with `Fin n`. Repeated
   entries in the state enumeration do not change the projected relation.
2. For a given `n`, enumerate the public roots and all `n` instructions.
   Each instruction chooses a parameter or a constructor and successor
   states. Each trial yields a finite equation system over the public
   names and two private copies of `Fin n`.
3. [Answers](Answers.lean) folds each trial into the premise of each
   row. It suffices to test nonvacuity of the enlarged premise and
   entailment of that row's conclusion. [Fast](Fast.lean) proves
   `fastVerify_iff` for this check on arbitrary candidate equations.

## Two independent checks of entailment

The search uses a congruence computation. [Flatten](Flatten.lean) names
the written subterms, including the conclusion. [Merge](Merge.lean)
and [Program](Program.lean) identify equated nodes and corresponding
children of identified constructors. Each nonterminal round strictly
reduces the number of representatives. A class with two distinct
constructor symbols rules out activation.

The remaining classes with no constructor are free. [Probe](Probe.lean)
assigns all of them a common root and then changes one root at a time.
A free state loops back to itself at every child. Two distinct labels
suffice, even if both have positive arity. Changing one free root
distinguishes it from any other class. If two states agree in every
probe, their values in *any* model form a bisimulation. [Compare](Compare.lean)
therefore tests at most one more probe than the number of states.
[Bisim](Bisim.lean) compares trees exactly by deleting incompatible
pairs until none remain.

The reference test in [Check](Check.lean) instead enumerates all
labelled graphs with one state per written occurrence plus one spare.
[Compress](Compress.lean) preserves the explicit constructors of
an arbitrary model. [Reflect](Reflect.lean) shows that agreement in
all such compressions implies equality in that model.
`fastVerify_eq` and `tryStage_eq` prove agreement with the reference
checker and search, respectively.

The search still has exponentially many candidates. The Lean results
give executable finite stages and their exact success criterion.
They do not provide a running-time bound or a formal encoding into
a particular machine model.

## Arbitrary finite families

[Family](Family.lean) and [Uniform](Uniform.lean) remove the two-row
and alphabet-size assumptions for the upper bound. `Family.run_iff`
states the same finite-stage criterion for any finite lists covering
the signature, public names and rows. No distinct letters need to be
supplied. With one symbol, even one of positive arity, all ground trees
coincide. With no symbols there are no ground trees. In that case only a
nonempty public roster together with a nonempty row roster prevents
activation. `Family.run_sound` checks each returned system.

# Checking formulas with named variables

[Pipeline.lean](Pipeline.lean) contains the main result.
`SortModel.accepted` says that a successful check implies the original
formula at every valuation in every world, provided the solver's
successful answers are correct. A world interprets declared constants.
A name determines the sort of a variable. A quantifier overwrites a list
of names, so repeated names and shadowing have a definite meaning.
See [Language.lean](Language.lean) for the semantics.

## Which variables have to agree?

For an ordinary existential, the conjuncts x = a and x = b need the
same x. Solving them separately would lose a = b. The checker can split
x = a from y = b when neither side reads the other bound variable.
[Groups](Groups.lean) merges conjuncts that share a bound variable,
including indirect connections. [Miniscope](Miniscope.lean) proves
that the resulting groups admit independent witnesses.

Scheme inhabitation (`satEx`) can choose a world as well. Even groups
with no common variables can disagree on the constants. The checker
keeps one world for the whole group, even when no names remain bound.

## Eliminating equations

[Pick](Pick.lean) locates an exposed defining equation with an occurs
check. [Binding](Binding.lean) proves the one-point rule.
[Substitute](Substitute.lean) declines a replacement when a binder
could capture one of its variables. A change of world presents a
second problem. An expression naming a constant may denote a different
value in the inner world. [Coordinates](Coordinates.lean) copies
the relevant outer values into variables. [Attempt](Attempt.lean)
tries direct substitution first and uses the copies as a fallback.

[Simplify](Simplify.lean) combines these transformations with the
[opposite inequalities](Opposite.lean) rule. Every pass preserves
meaning. The amount of fuel affects the shape of the result.
[Clean](Clean.lean) discharges reflexive comparisons and removes
trivial connectives.

## Checking the remaining obligations

[Split](Split.lean) descends through conjunctions, implications and
universals. [Fresh](Fresh.lean) checks that moving the premises across
binders preserves their meaning. [Route](Route.lean) distinguishes
counterexample requests from requests for a model. A successful
counterexample check needs a correct unsatisfiability answer. A model
check needs a correct satisfiability answer. Unknown answers fail.
[Finite](Finite.lean) and [Solver](Solver.lean) give a complete
implementation over enumerated finite domains and worlds.

[Witness](Witness.lean) checks the scope of a supplied term.
[Hoist](Hoist.lean) moves the pinned value across intervening
quantifiers under independence hypotheses. For the residual variables
requiring terms, [Strengthen](Strengthen.lean) asks one stronger
universal question. A proof then permits any fixed choice of base
values. Checking each sort separately could leave the two choices
dependent on one another. See `Separate.no_pair` in Witness.

For executable instances see the [integer checker](../Indexed/README.md)
and [bounded distributive lattices](../Lattice/README.md). The
[rational transfer proofs](../Rational/README.md) address which answers
survive a change of number system.

# Repaired thesis results in Lean

The two branches `u = Num(0) ⇒ n = 0` and `u = Num(1) ⇒ n = 1`
admit the answer `u = Num(n)`. A search that solves the type problem
first can discard this equation. Both numerical goals then have the same
premise. [Examples.independent_fails](Examples.lean) rules out **every**
product of a type relation and an independent side relation for these
two live branches.

The [replacement for Theorem 4.5](../../../jca/agent-collab/thesis-review-2.md#L21)
keeps the written type equations and the validity witnesses fixed while
checking the side conditions. [`combination`](Enumerator.lean#L113) and
[`combination_flat`](Enumerator.lean#L124) prove that the exhaustive
stream emits exactly the admissible written answers. The former handles
two or more possible type roots. The latter handles the one-root case,
including a single ground constant. [`combination_of_inhabited`](Review2.lean#L109)
joins both cases via [`Ty.cases_of_inhabited`](Flat.lean#L21). The
[companion correspondence note](../../../jca/agent-collab/thesis-review-2-correspondence.md)
matches §1 of Review 2 line by line against this library and states the
exact hypotheses and scope boundaries.

## Run the checker

From the repository root, run the following commands.

```sh
cd lean
lake build JCA.Thesis
lake env lean --stdin <<'LEAN'
import JCA.Thesis
open JCA.Thesis.Examples
#eval (verdict link, verdict [], verdict [.types (.hole ()) (box (.hole ()))])
#eval (nestedVerdict false, nestedVerdict true)
#eval bitSolver.probe.batch [()] 0 ((product.engine L).positive universal uniqueType)
LEAN
```

[FiniteExamples.lean](FiniteExamples.lean) proves these results in the
kernel. The first line gives `(true, false, false)` for the shared link,
the empty answer and a type cycle. The second gives `(false, true)` for
the same nested equation before and after moving its type output past
the universal input. The final line gives `true` for `∀x. x = Unit` in
the one-constant type algebra.

The example solver enumerates two side values. The free types in the
first two tests form an infinite set. [`FiniteSide.verify_iff`](Finite.lean#L154)
decides a supplied presentation and witness tuple for any finite side
models with enumerated carriers, decidable equality and decidable predicates.

## What the combination proof checks

1. [Scan.lean](Scan.lean) descends through equal type constructors. It
   finds a clash, a forced binding, or a list of side equations. A type
   binding with a proper occurrence of its own variable is impossible
   by tree size. [`Equations.solve_exact`](Solve.lean) characterizes all
   ground solutions of the original equations at each side valuation.
   [`joint_projection`](Coverage.lean#L12) gives the
   [repair of A.12](../../../jca/agent-collab/thesis-review-1.md#L52).
2. [`Matrix.strict`](Matrix.lean#L104) solves the premise and the answer
   together. The remaining type holes are arbitrary in the conclusion.
   Consistency supplies a row for each branch. If a single sort violates
   its local entailment, change just that component of the branch row
   and use the solved type equations to extend it.
3. [`compatibility`](Game.lean#L230) factors a mixed positive game into
   the universal freshness test and one game per side sort. At any depth,
   fixing a tree fixes each exposed leaf. Each leaf gets its own
   existential move at the time of the enclosing type. The [address
   compiler](Addresses.lean) distinguishes repeated occurrences.
   [`Quantifiers.mixed`](Quantifiers.lean#L202) relates the causal
   strategy semantics to ordinary nested quantification, and
   [`Review2.lean`](Review2.lean) composes it directly with both engines
   ([`Scope.positive_holds`](Review2.lean#L45),
   [`Flat.positive_holds`](Review2.lean#L78)) and adds controls for
   repeated universal holes, straddling repeated leaves, and a one-field
   `Flat` signature.
4. [Flat.lean](Flat.lean) proves that a single inhabited constructor has
   no recursive children. [FlatGame.lean](FlatGame.lean) expands every
   type move into its side fields at the original time. Both cases
   produce finite [single-sort queries](Query.lean).
5. [`Policy.compile_iff`](Candidate.lean#L103) checks
   [Definition 4.1](../../../doc/lukstafi-phd-thesis.tm#L3740).
   It substitutes one tuple of terms simultaneously in validity.
   Branches see the original answer. The weak escape exemption tests
   the original atom under its closure prefix. The strong check uses
   the written head. [Examples.lean](Examples.lean) includes an equation
   whose witness makes it an identity while the raw escape test fails.
6. Each [component stream](Enumerator.lean) supplies ordinary syntactic
   answers to two kinds of calls. A closed game uses the empty premise.
   A live entailment uses an all-universal prefix. For these calls the
   written conclusion or the empty answer suffices whenever any semantic
   answer exists. [Search.lean](Search.lean) dovetails finite stages,
   so a negative call cannot block another candidate.

The user of the theorem supplies finite naming contexts, the parameter
and scope conventions, a source covering the well-sorted candidate syntax
and a sound, covering enumerator for each side sort. Context indices can
represent successive extensions by fresh names. The theorem keeps each
presentation literally, including redundant atoms. It assumes the syntax
source covers these contexts and does not implement a parser or assign
canonical names. It places no cardinality bound on the inhabited side
carriers. Search may run forever when no answer exists.

[`Coverage.glue`](Coverage.lean#L70) also proves the term-instantiated
coverage implication for plug-ins that keep the interface rigid and
introduce disjoint private side names. The exhaustive theorem needs no
such optimization. The development concerns the repaired mathematical
algorithm. It does not certify the OCaml implementation of Table 4.1.

## Related checks

* [Reachability.lean](Reachability.lean) proves the
  [source-case normalization rule](../../../jca/agent-collab/thesis-review-1.md#L8).
  Relevance checks every alternative. A required source witness needs
  only one. It also proves when positive goals can enrich a negative guard.
* [Payload.lean](Payload.lean) uses the shared [unifier](../Unification.lean)
  through [Matching.lean](Matching.lean). Two marked calls force an
  unsound ground instance of any single conjunctive scheme covering both.
  For the [indexed payload family](../../../jca/agent-collab/thesis-review-1.md#L102),
  exactly `m` sound equational schemes suffice to cover the `m` axes.
* [Height.lean](Height.lean) proves the
  [finite-height theorem](../../../jca/agent-collab/thesis-review-2.md#L112)
  for tuple patterns. Strict inclusion increases the expanded node count
  minus the number of distinct holes. [Sharp.lean](Sharp.lean) gives
  `2^(n+1) - 1` strict changes retaining a target forced by `n+1` short
  equations. [Interpolation.lean](Interpolation.lean) refutes
  [Axiom A.18](../../../doc/lukstafi-phd-thesis.tm#L8115) for conjunctions
  of free equations and exhibits an infinite descending chain when the
  target is empty.
* [`Iteration.System.finite`](Iteration.lean#L109) bounds the number of
  successful target-preserving semantic updates before a stationary
  solution. It assumes nonempty tuple-pattern components and monotone
  heads. It gives no bound on the search for such updates or on the
  original Table 4.4 procedure.
* [Drift.lean](Drift.lean) proves the greatest invariant for integer
  guards with a constant change per observed row. In the scalar example
  the limit is `x ≤ 0 ∧ d ≤ 0`, yet every exact one-step refinement
  strictly strengthens the previous one.

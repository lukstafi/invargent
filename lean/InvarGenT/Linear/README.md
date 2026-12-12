# Integer proofs for indexed obligations

An append step takes a list of length `n = k + 1` and a list of length `m`.
The recursive call returns length `k + m`. [Append.lean](Append.lean) checks
both the result equation `n + m = (k + m) + 1` and the premise
`0 ≤ k + m`. Dropping `0 ≤ m` breaks the second proof. Forgetting the
constructor's extra element breaks the first.

Run from the repository root with the pinned Lean toolchain and Std.

```sh
cd lean
lake build InvarGenT.Linear
lake env lean --stdin <<'LEAN'
import InvarGenT.Linear
open InvarGenT.Linear InvarGenT.Indexed

#eval [run solve 0 Append.consGoal, run solve 0 Append.wrong,
       run piecewise 0 Maxima.triangle]
#eval (Trace.extract Replay.rows).map fun c => (List.range 3).map (fun i => c.weight i)
#eval Presburger.Examples.coordinates (.model Presburger.Examples.nonuniform)

example (ρ : Val) : valid ρ Append.consGoal :=
  checked trusted (n := 0) (by decide) ρ
example (ρ : Val) : valid ρ Presburger.Examples.half :=
  Presburger.verify_sound (n := 0) (by decide) ρ
LEAN
```

Expect `[true, false, true]`, `some [1, 1, 1]` and `some (some (5, -7))`.
The examples use kernel reduction. The evaluations only display results.

## Choosing a solver

Each procedure has type `Indexed.Solver`. A counterexample request passes
on `unsat`. A model request passes on `sat`. The checker rejects `unknown`.
All three solvers use the semantics of [Indexed.Arithmetic](../Indexed/Arithmetic.lean).
Variables range over unbounded integers. Declared coordinates denote zero
in the single world. An index variable should use `.var`.

| Procedure | Trust theorem | Scope |
| --- | --- | --- |
| `Linear.solve` | `Linear.trusted` | Fast, bounded affine refutations and simple models |
| `Linear.piecewise` | `Linear.piecewise_trusted` | Retry failed implications by splitting min and max |
| `Linear.Presburger.solve` | `Linear.Presburger.trusted` | Exact integer projection with alternating quantifiers |

For a complete validity test on a supported input, use
`Presburger.verify n p`. It first tries `Indexed.run piecewise n p`.
If that fails, it asks for a counterexample to the original formula.
[Pipeline.lean](Pipeline.lean) proves `verify_iff` for every simplification
fuel `n`. The sound direction `verify_sound` needs no fragment assumption.

## Affine refutations and replay

[Rows.lean](Rows.lean) represents the inequality `0 ≤ r` by an integer
constant and sparse coefficients. Its exact negation is `0 ≤ -1 - r`.
[Eliminate.lean](Eliminate.lean) adds this negation to the premises.
A Fourier–Motzkin step takes nonnegative combinations of opposite bounds
to cancel one variable. A negative constant refutes the conjunction.
The solver stops after 32 projections or if more than 64 nonconstant rows
enter a step. Every successful proof survives arbitrary integer valuations.

[Encode.lean](Encode.lean) splits equalities into two bounds and accepts
multiplication when a normalized operand has no variable terms.
[Goals.lean](Goals.lean) forgets premises that read a rebound variable.
An existential can use the current assignment as a witness. A model query
tries the uniform assignments 0, 1 and −1. An unrecognized premise can be
discarded. An unrecognized goal can still follow from inconsistent premises.

[Coverage.lean](Coverage.lean) proves that `Trace.extract` succeeds exactly
when `refute` succeeds with the same budgets. The certificate combines
original rows by natural-number weights. [Combination.lean](Combination.lean)
checks it independently and proves the weighted sum is negative at every
valuation. [Replay.lean](Replay.lean) adds `-1 - k - m`, `k` and `m` to
get `-1`. A missing input or altered multiplier fails replay.

[Pieces.lean](Pieces.lean) splits min and max at complementary guards,
assigning ties to the first path. It caps each term at 64 alternatives,
retaining an unknown value if the cap is exceeded.
[Alternatives.lean](Alternatives.lean) falls back to common affine premises
above 128 premise paths. Every satisfying assignment retains a path.
[Maxima.lean](Maxima.lean) checks the triangle inequality and exhibits
the counterexample lost by dropping the negative arm of absolute value.

## Exact integer projection

[Fragment.lean](Fragment.lean) defines `Presburger.supported`. It allows
conjunctions, implications and arbitrary nesting of the indexed binders, including
`satEx`, plus min, max, addition, subtraction and multiplication by a
variable-free expression. [CompileTerm.lean](CompileTerm.lean) and
[Compile.lean](Compile.lean) translate to Boolean combinations of affine
inequalities and positive-modulus divisibility tests. A normalized constant
can occasionally admit a product beyond the syntactic fragment. Unsupported
products such as `x * x` return `unknown`.

The key step eliminates one existential variable `x`.

1. [Period.lean](Period.lean) computes a common positive period `D` of the
   divisibility tests. Moving by `D` can only change an inequality.
2. [Boundary.lean](Boundary.lean) walks a witness towards zero in steps of
   `D`. Either it reaches `|x| < D` or a row `a*x + b` changes sign on the
   next step. At that witness, `a ≠ 0` and `|a*x + b| ≤ |a| D`.
3. [Project.lean](Project.lean) enumerates every such row and bounded
   value, including the row `x` for witnesses near zero. Solving the row
   equation yields a candidate numerator and positive denominator.
   [Substitution.lean](Substitution.lean) requires exact division and
   clears denominators in the remaining predicates. `QF.project_iff`
   proves the resulting finite disjunction equivalent to the existential.
4. [Quantify.lean](Quantify.lean) eliminates blocks from right to left.
   It reconstructs choices from left to right. Universals use negation.
   [Presburger.lean](Presburger.lean) proves `correct` for both answers on
   supported requests. `search_matches` validates the returned assignment
   of the free variables, including counterexample assignments.

This algorithm has no search cap. Products of periods, large coefficients,
branching and repeated projection can make it expensive. Use small examples.

[IntegerExamples.lean](IntegerExamples.lean) proves that every integer lies
between `2*m` and `2*m + 1` for some integer `m`. Reversing the quantifiers
fails. Requiring exact equality also fails. The same file shows why
`Presburger.run_iff` assumes support of the *prepared* formula and checks
freshness. A binder can shadow a premise variable, and the simplifier can
alias a constant coordinate to a variable. The direct fallback in
`Presburger.verify` handles both examples on the original formula.

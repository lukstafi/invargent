## Notes on the November 30 run

These observations come from InvarGenT `72d7d32` on the Apple M4 Pro named in [the archived results](../results/floor_division.md).

**Which type tests floor division.** (This paragraph describes the checker of November, which read indices as reals. The note of December 8 below replaces it for integer indices.) The existential type does. Under the universal type the search chooses `k`. The checker's obligation at a call is `∃k. 2 k ≤ n ∧ n ≤ 2 k + 1` over the reals, and `k = n/2` satisfies it. A program accepted under the universal type has therefore not been shown to tolerate rounding.

**bsearch.** `look` reads the array at `m = div2 (hi + lo)`, which needs `0 ≤ m`. From `0 ≤ lo ≤ hi` and the band, the rationals give `lo - 1/2 ≤ m`. Integer indices give `lo ≤ m`. With `lo = hi = 0`, the rational band admits `m = -1/2`, so it fails to justify the read under the original bounds. The search reaches the 180 s limit. With `look` annotated with its original type it reports "Answers do not converge". The test `if lo <= m`, which always succeeds at run time for these inputs, supplies the missing fact. The search accepts the original types with both the test and the annotation. Under the universal type a typing exists with `k = (hi + lo)/2`, which the search misses even with the annotation.

*December 8, 2026.* After #205 began rejecting unreachable real-code arms, the dead `else NotFound` branch of `if lo <= m` in `liquid_bsearch.existential.tested.gadt` and `liquid_bsearch.existential.tested_annotated.gadt` became `else assert false` (#254). Under `lo ≤ hi` and `2 m ≤ hi + lo ≤ 2 m + 1`, the negated test `m + 1 ≤ lo` is unsatisfiable. With that change, `liquid_bsearch.existential.tested_annotated.gadt` checks again with its original types; `liquid_bsearch.existential.tested.gadt` still stops at `Answers do not converge`.

**heapsort.** `buildheap` starts its loop at `div2 size - 1`, and `heapify` compares its indices with `size` before each access. No inferred type depends on the value of the half. An existential type is opened by `let`, so under the existential type the inline call is a type error ("Type mismatch"). Once the result is let-bound, the program is accepted with its original types.

**fft.** The four expressions that call `div2` or `div4` inline need the same let-binding. After it the search reports "Answers do not converge". The grammar accepts a type scheme only on a toplevel definition, so the loops inside `fft` cannot be annotated, and the original type on `fft` itself does not help. With the last `loop1` moved to the top level, the message becomes "Quantifier violation (numeric inequality)", between an index and four times another. We found no accepted version. Under the universal type the program is accepted with its original type.

*December 8, 2026.* The grammar now accepts a type scheme on a local `let rec` (#248). A name the local scheme does not quantify refers to the enclosing definition's written scheme.

**The other programs.** Seven of them declare `div2` and never call it. Under the universal type, `liquid_bsearch_harder`, `liquid_bsearch_simpler` and `liquid_bsearch2_simpler` are accepted with types that cover only small inputs: an array of size 1, an array of size at most 7/2, an upper index of at most 0. For `liquid_fft_full`, `liquid_fft_full_asserted` and `liquid_fft_tests` the search answers and the checker cannot decide the obligations of `div2`'s band in `ffttest`.

**The primitive's code.** The variants keep the OCaml implementation, which rounds toward zero. Its result lies in the band on nonnegative integers and on negative multiples of the divisor. The LiquidHaskell ports use `div`, which rounds down. The checker trusts the declared types of external primitives, so this experiment checks inference under the declared bands.

## December 4 run with integer elimination

The compiler and the floor driver both came from `2dd5442e1626`. The eleven whole DSolve programs ran on mac-studio with OCaml 5.5.1 and Z3 5.4.1. The programs `dotprod`, `bcopy`, `queen`, `isort`, `tower`, `matmult`, `simplex`, and `gauss` have no division primitive and checked with zero source type annotations.

```sh
python3 bench/floor_division.py --jobs 2 --infer-timeout 75 --check-timeout 60000 \
  --out /tmp/invargent-floor liquid_dotprod liquid_bcopy liquid_bsearch \
  liquid_queen liquid_isort liquid_tower liquid_matmult liquid_heapsort \
  liquid_fft liquid_simplex liquid_gauss
```

| Program | Original exact contract | Existential floor contract | Universal floor contract |
| --- | --- | --- | --- |
| `bsearch` | Checker refuted an exact quotient | Numeric abduction failed. The version with both the annotation and the run-time test checked. | Search failed to converge, including with the annotation. |
| `heapsort` | Checker refuted an exact quotient | The inline use failed to type. Let-binding the quotient checked with zero type annotations. | Checked with zero type annotations. |
| `fft` | Checker refuted exact quotients | The inline use failed to type. The let-bound versions failed to converge, and the hoisted version reached the compiler time limit. | Checked with zero type annotations. |

The 25 runs include the generated floor variants and the hand-edited sources. Of these, 12 checked, 9 stopped in search, 3 were refuted by the checker, and 1 reached the compiler time limit. The declarations cover floor division on all integer indices. The benchmark driver retains the corpus's external OCaml implementations, as in the November run.

The base revision `aa1f6983efea` ran the same 25 source variants with the same compiler and checker limits. Its driver received the checker timeout through a wrapper. One verdict differed. The base reported a numeric quantifier violation for the hoisted existential `fft` variant. The run with rounding reached the compiler time limit on that variant.

Bounding the rounded integer retry to the shared retry pool (PR #215, starting at `a4ca6e68`) removes that timeout. On the same 25-variant command (Apple M4 Pro, OCaml 5.5.1, Z3 5.4.1), the hoisted existential `fft` variant reports the numeric quantifier violation again instead of hitting the 75 s limit. The other 24 verdicts are unchanged: 12 checked, 10 stopped in search, 3 were refuted by the checker, and none timed out.

## December 8: the universal contract under the integer checker

The November note says that only the existential type tests floor division. That was true while the checker read every index as a real. Since #147 the checker declares an `int` index as an integer, and over the integers the band `2 k ≤ n ≤ 2 k + 1` has one solution for each `n`: for `n = 2 j` it gives `j - 1/2 ≤ k ≤ j`, and for `n = 2 j + 1` it gives `j ≤ k ≤ j + 1/2`. So `div2 : ∀n, k[2 k ≤ n ∧ n ≤ 2 k + 1]. Integer n → Integer k` says that `div2` returns the floor, as the existential type does.

Over the rationals the two types differ, and the search works over the rationals. The band is an interval of width 1/2 there. Under the existential type the search must show that the rest of the program is typed for every rational `k` in the band. That is more than the integers ask, and it is where `bsearch` meets `m = -1/2`. Under the universal type the search may choose one `k` in the band, and it takes `k = n/2` even when `n` is odd. That is less than the integers ask: read over the rationals, the universal type gives `div2 n` more than one result, which is true of no function.

Acceptance under the universal type is sound because the checker does not use the search's derivation. It drops a fractional witness and decides `∃k. band ∧ rest` over the integers at each call, with the band as an obligation. A program that needs `m + m = x` after `let m = div2 x` passes the search and is refuted by the checker. The suite keeps that program as the case "the universal floor contract is checked over the integers". For a row that states the contract universally, the inferred types are therefore the checker's result about floor division and the search's result only about a quotient it was free to choose.

Under the universal contract `heapsort` and the five `fft` fixtures check with the signatures of their exact versions. They need no let-binding and no annotation, and the checker decides them under its resource limit alone (InvarGenT `5a337f8`, OCaml 5.5.1, Z3 5.4.1). The maintainer decided on December 8 (#247) that the five `fft` rows of the DSolve tier state the contract this way. Their existential versions stay as `examples/<name>_existential_floor.gadt`. Of those, `fft_tests` checks and the other four stop in search.

`heapsort` keeps the existential contract, under which it already checks once the quotient is let-bound. Two things favour it there. The search's own reasoning is sound for it. And its Horn export is an ordinary CHC problem, while under the universal contract the quotient index chosen at a call is an existential head, which the ordinary CHC solvers do not take: `heapsort` would have one, as its exact version does. The universal `fft` and `fft_simpler` have four, `fft_full` and `fft_full_asserted` six, and `fft_tests` none, the same counts as in their exact versions.

`bsearch` keeps the existential contract. Under the universal one the search chooses the quotient and takes `k = lo`. Then `liquid_bsearch_harder`, `liquid_bsearch_simpler` and `liquid_bsearch2_simpler` are accepted with the small-input types described above, and the other five fixtures do not converge.

**Why `bsearch` stops under the existential contract.** Two causes were observed at `5a337f8`, with a temporary print of each pass's invariant for `look key vec lo hi` on an array of size `n`.

The first cause needs no integer reasoning. The first pass abduces the weakest precondition of the array read, `(1/2) hi + (1/2) lo + 1 ≤ n`. Each later pass pushes the newest atom through the recursive call `look key vec (m + 1) hi`, which gives `(3/4) hi + (1/4) lo + 3/2 ≤ n`, then `(7/8) hi + (1/8) lo + 7/4 ≤ n`, and so on to the iteration limit. The inductive precondition is `hi + 1 ≤ n`. It follows from the same band with one more use of the guard `lo ≤ hi`, and the exact version finds it in the first pass. The variant with the run-time test `if lo <= m` shows this cause alone: it finds `0 ≤ lo` and fails on the upper bound.

The second cause is the order of the integer retry. With the original type written on `look`, the read needs `0 ≤ m`, which follows from `0 ≤ lo ≤ hi` and the band only over the integers. Rational abduction does not fail there. It answers by strengthening the written precondition, and rounding is tried only after a rational failure. With rounding tried first, in an experiment, the annotated program checks with its written type and no run-time test. The same experiment changed one inferred type in the suite: the postcondition of `run` in `shared_result_allowance` became three pairwise bounds, equivalent to the bound on the sum over the integers and weaker over the rationals.

*December 9, 2026.* Pre-abduction integer entailment (#274) fixes the second cause without moving rounding ahead of rational abduction. Before `choose false` runs, `Abduction.abd` drops any integer-linear inequality goal that a branch's extremum-free premise (together with equations under that premise and atoms concluded under strictly weaker premises) already entails over the integers and not over the rationals. `liquid_bsearch.existential.annotated.gadt`, annotated twins of all eight `liquid_bsearch*` rows, and cut-free `liquid_bsearch2_harder4_annotated` and `liquid_bsearch2_harder4_annotated_inplace` check with their written types and no run-time test. Among the eight unannotated rows, `liquid_bsearch2_simpler` now converges and checks, though with the strengthened upper bound `n + (3/2) ≤ i` (the first cause, #247); the other seven still stop in search or hit the 60 s cap. In `shared_result_allowance`, `test`'s premise on pass 3 consists of `run`'s three pairwise bounds, which genuinely entail `total`'s sum bound over the integers, so `run` converges to the integer-equivalent pairwise bounds without `affine_retry`. Both rounded-retry tests on `agree2` stay unchanged because equations are never dropped by the pre-check.

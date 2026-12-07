## Notes on the November 30 run

These observations come from InvarGenT `72d7d32` on the Apple M4 Pro named in [the archived results](../results/floor_division.md).

**Which type tests floor division.** The existential type does. Under the universal type the search chooses `k`. The checker's obligation at a call is `∃k. 2 k ≤ n ∧ n ≤ 2 k + 1` over the reals, and `k = n/2` satisfies it. A program accepted under the universal type has therefore not been shown to tolerate rounding.

**bsearch.** `look` reads the array at `m = div2 (hi + lo)`, which needs `0 ≤ m`. From `0 ≤ lo ≤ hi` and the band, the rationals give `lo - 1/2 ≤ m`. Integer indices give `lo ≤ m`. With `lo = hi = 0`, the rational band admits `m = -1/2`, so it fails to justify the read under the original bounds. The search reaches the 180 s limit. With `look` annotated with its original type it reports "Answers do not converge". The test `if lo <= m`, which always succeeds at run time for these inputs, supplies the missing fact. The search accepts the original types with both the test and the annotation. Under the universal type a typing exists with `k = (hi + lo)/2`, which the search misses even with the annotation.

**heapsort.** `buildheap` starts its loop at `div2 size - 1`, and `heapify` compares its indices with `size` before each access. No inferred type depends on the value of the half. An existential type is opened by `let`, so under the existential type the inline call is a type error ("Type mismatch"). Once the result is let-bound, the program is accepted with its original types.

**fft.** The four expressions that call `div2` or `div4` inline need the same let-binding. After it the search reports "Answers do not converge". The grammar accepts a type scheme only on a toplevel definition, so the loops inside `fft` cannot be annotated, and the original type on `fft` itself does not help. With the last `loop1` moved to the top level, the message becomes "Quantifier violation (numeric inequality)", between an index and four times another. We found no accepted version. Under the universal type the program is accepted with its original type.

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

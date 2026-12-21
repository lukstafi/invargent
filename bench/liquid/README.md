# LiquidHaskell ports

## Toolchain

LiquidHaskell supports one GHC version per release. These ports use
LiquidHaskell 0.9.14.1.1 with GHC 9.14.1 and cabal-install 3.16.1.0, installed
with ghcup by `../setup.sh --liquid`. LiquidHaskell calls z3 on `PATH`; 5.4.1
works. `cabal.project` pins the compiler and the Hackage index state, and
`cabal.project.freeze` the version of every dependency.

```bash
PATH=$HOME/.ghcup/bin:$PATH cabal build
```

The first build compiles LiquidHaskell itself. Each module is checked as it
compiles, and the build reports `LIQUID: SAFE` or the failing subtyping
obligation. Run `python3 check.py` here for a fresh build and the controls.

## Two ports per DSolve example

Both sets come from this project. The second pass used the eleven
`examples/liquid_*.gadt` programs, the specifications in `Arr`, `Mat` and
`Ext`, and LiquidHaskell documentation. The agent read the counting
rules and the first ports’ counts in the earlier version of this README.
It committed `Blind/` before reading the first implementations in `src/`
or the descriptions of the `tower` qualifier and `gauss` helper signature.
It could rearrange loops and arguments while keeping the algorithms and
primitives.

We count one line per refinement signature or qualifier in the port.
We exclude ordinary Haskell types and the library that supplies the
external primitives. Termination checking is off. The script requires
SAFE for each port. It deletes each refinement line separately and
requires UNSAFE. For both unannotated binary searches it instead lets
the high index reach the array length and requires UNSAFE.

| Example | Original | Blind | Minimum | Upstream signatures |
|---|---:|---:|---:|---:|
| dotprod | 1 | 1 | 1 | 1 |
| bcopy | 1 | 1 | 1 | — |
| bsearch | 0 | 0 | 0 | 1 |
| queen | 1 | 1 | 1 | — |
| isort | 1 | 1 | 1 | 2 |
| tower | 2 | 1 | 1 | — |
| matmult | 1 | 1 | 1 | 6 |
| heapsort | 2 | 2 | 2 | 6 |
| fft | 1 | 1 | 1 | — |
| simplex | 1 | 1 | 1 | — |
| gauss | 2 | 1 | 1 | — |
| Total | 13 | 11 | 11 | |

After all checks pass, `check.py` writes both counts and the smaller
one to `../liquidhaskell.tsv`. Ties retain the first port. Every line
in the minimum column specifies an entry point. Heapsort exports two,
the sort and the printer. The deletion test measures necessity in that
version of the code. It gives no lower bound across rewrites.

- In `tower` the first port gives `move` a qualifier for the end of
  the source block, `s + n <= sz`. The blind port passes the last
  occupied index and represents the disk count by its predecessor.
  Its local Haskell type fixes the count at `Int`.
- In `gauss` the first port specifies that `getRow` returns a row as
  long as the matrix is wide. The blind port closes over the matrix
  and width. As in the fixture, normalization and elimination edit
  extracted copies.
- In `dotprod` the first port uses immutable vectors of equal length.
  The blind port uses `Arr` and admits a longer second argument.
  The blind versions also admit an empty matrix in `gauss`, negative
  finish indices in `isort` and independent bounds on the two sizes
  in `heapsort`. None narrows the first port's domain.
- `div2` and `div4` use floor division. The blind FFT computes the
  other three butterfly indices from the first and continues the
  permutation directly from the index calculation. Both matrix
  products retain the source's unusual branch for advancing the fill loop.

## Upstream sources

We searched the Haskell and literate Haskell sources of LiquidHaskell
[v0.9.14.1.1](https://github.com/ucsd-progsys/liquidhaskell/tree/d82390c815d53461a85aa5eaf0eed660f337f5cf/tests),
the [tutorial](https://github.com/ucsd-progsys/liquidhaskell-tutorial/blob/077437f37e77d13a28ffabbf9be0330f88055ba6/src/Tutorial_07_Measure_Int.lhs) and
[Introduction to Refinement Types](https://github.com/ucsd-progsys/intro-refinement-types/blob/099e7ef508aa2b48de767762b36f06805e930b92/src-120/04-case-study-insertsort.lhs)
by program and operation names, then read the matching definitions.
A dash means we found no annotated counterpart in that search. In particular
the tutorial's [`memcpy`](https://github.com/ucsd-progsys/liquidhaskell-tutorial/blob/077437f37e77d13a28ffabbf9be0330f88055ba6/src/Tutorial_11_Case_Study_Pointers.lhs#L920-L934)
calls a foreign primitive.

The last column in `../dsolve.tsv` counts each refinement signature
for the operation and its helpers once, however many lines it spans.
We exclude library operations, type aliases, invariants and unrelated
entry points. We read these sources without running them or testing
whether their annotations are necessary.

The source table also gives the physical line counts, excluding blank
lines, delimiter-only lines and termination metrics. The unannotated
queens and FFT programs fall outside the comparison.

To check the five annotated examples without cloning full histories, set
`upstream` to a directory outside the checkout, fetch only the two pinned
commits into fresh bare repositories, and run `check_upstream.py` from here
(existing local clones that contain those commits also work).
The script reads the commits linked below directly from Git. It locates
each named refinement, checks its line range and adds up the physical
lines for each example. It compares the number of signatures with the
last columns of the ports table and `../dsolve.tsv`.

```bash
(
  set -eu
  git init --bare "$upstream/liquidhaskell"
  git -C "$upstream/liquidhaskell" fetch --depth=1 \
    https://github.com/ucsd-progsys/liquidhaskell.git \
    d82390c815d53461a85aa5eaf0eed660f337f5cf
  git init --bare "$upstream/liquidhaskell-tutorial"
  git -C "$upstream/liquidhaskell-tutorial" fetch --depth=1 \
    https://github.com/ucsd-progsys/liquidhaskell-tutorial.git \
    077437f37e77d13a28ffabbf9be0330f88055ba6
  python3 check_upstream.py "$upstream/liquidhaskell" "$upstream/liquidhaskell-tutorial"
)
```

| Example | Lines | Source ranges | Scope |
|---|---:|---|---|
| dotprod | 3 | [Vector2.hs](https://github.com/ucsd-progsys/liquidhaskell/blob/d82390c815d53461a85aa5eaf0eed660f337f5cf/tests/pos/Vector2.hs#L48-L57) 48–50 | Exported dense product. The module also declares an invariant on `Int` at line 13. |
| bsearch | 7 | [BinarySearch.hs](https://github.com/ucsd-progsys/liquidhaskell/blob/d82390c815d53461a85aa5eaf0eed660f337f5cf/tests/pos/BinarySearch.hs#L18-L27) 19–25 | One signature for `loop`. Line 26 gives a termination metric. |
| queen | — | [nofib queens](https://github.com/ucsd-progsys/liquidhaskell/blob/d82390c815d53461a85aa5eaf0eed660f337f5cf/tests/benchmarks/nofib/imaginary/queens/Main.hs) | Counts placements on lists. No Liquid specifications. |
| isort | 10 | [Insertion.hs](https://github.com/ucsd-progsys/liquidhaskell/blob/d82390c815d53461a85aa5eaf0eed660f337f5cf/tests/benchmarks/vector-algorithms-0.5.4.2/Data/Vector/Algorithms/Insertion.hs#L52-L99) 52–55, 71–76 | Range sort and its worker. |
| matmult | 12 | [Tutorial 7](https://github.com/ucsd-progsys/liquidhaskell-tutorial/blob/077437f37e77d13a28ffabbf9be0330f88055ba6/src/Tutorial_07_Measure_Int.lhs#L525-L738) 525, 536–538, 547, 697–699, 731, 734–736 | Vector operations, product and transpose. The student must implement `txgo`. |
| heapsort | 29 | [Heap.hs](https://github.com/ucsd-progsys/liquidhaskell/blob/d82390c815d53461a85aa5eaf0eed660f337f5cf/tests/benchmarks/vector-algorithms-0.5.4.2/Data/Vector/Algorithms/Heap.hs#L68-L243) 68–71, 168–172, 189–193, 202–207, 221–226, 240–242 | Four-way heap. The module requests `--compile-spec`. |
| fft | — | [fft.hs](https://github.com/ucsd-progsys/liquidhaskell/blob/d82390c815d53461a85aa5eaf0eed660f337f5cf/tests/todo/fft.hs) | Recursive complex transform under `todo`. No Liquid specifications. |

Other versions illustrate the effect of the interface.
[Vector1b](https://github.com/ucsd-progsys/liquidhaskell/blob/d82390c815d53461a85aa5eaf0eed660f337f5cf/tests/pos/Vector1b.hs) has no refinement signature and
calls the product with the same vector twice. [Tutorial 7](https://github.com/ucsd-progsys/liquidhaskell-tutorial/blob/077437f37e77d13a28ffabbf9be0330f88055ba6/src/Tutorial_07_Measure_Int.lhs#L536-L548)
uses four lines for `vBin` and `dotProduct`.
[BinarySearchOverflow](https://github.com/ucsd-progsys/liquidhaskell/blob/d82390c815d53461a85aa5eaf0eed660f337f5cf/tests/pos/BinarySearchOverflow.hs#L22)
uses one line for `loop` plus separate aliases and an invariant.
[Search.hs](https://github.com/ucsd-progsys/liquidhaskell/blob/d82390c815d53461a85aa5eaf0eed660f337f5cf/tests/benchmarks/vector-algorithms-0.5.4.2/Data/Vector/Algorithms/Search.hs#L54-L60) shares six lines across three
bounded searches. The [list insertion sort exercise](https://github.com/ucsd-progsys/intro-refinement-types/blob/099e7ef508aa2b48de767762b36f06805e930b92/src-120/04-case-study-insertsort.lhs#L108-L114)
gives one line each to `sort` and `insert`.

## Overview programs

The assertions in `Overview/` use Haskell guards and `error` so the
goal survives deletion of the recursive function's specification.
We hold measure and datatype declarations fixed.

- For `flatten_pairs`, `CustomList` uses the fixture's constructors
  and a length measure. Removing the signature stating
  `count result = 2 * count input` makes the assertion fail.
  `FlattenPairs` proves the same assertion for built-in lists with
  no user qualifier or refinement signature. Dropping the second
  element of each pair makes the proof fail.

  Both ports import the additive `LenSum` qualifier from
  [GHC.List_LHAssumptions](https://github.com/ucsd-progsys/liquidhaskell/blob/d82390c815d53461a85aa5eaf0eed660f337f5cf/src/GHC/List_LHAssumptions.hs#L55).
  It proposes `len v = len xs + len ys` for three built-in lists whose
  element types can differ. In the solution for `flattenPairs`, Fixpoint
  uses the input list for both `xs` and `ys`. The empty branch gives
  zero on both sides. Each recursive step adds two elements to the
  result for one extra input pair.

  The unsigned `CustomList` query has the same guard obligation with
  `count` in place of `len`. The measure gives zero for `LNil` and one
  plus the tail's count for `LCons`. The list parameters of `LenSum`
  cannot range over `CustomList.List`, and the inferred result refinement
  is `true`. The signature supplies the missing equation.

  To inspect a query, add `-fplugin-opt=LiquidHaskell:--save-query` to the
  build's GHC options. LiquidHaskell writes the binary query
  `.liquid/<Module>.hs.bfq` before it pretty-prints the query, and the
  printer can stall, as it did on `Blind.Simplex`. Bound the build with
  `timeout`. A `.bfq` file written before the stall is usable: in #891 the
  `FlattenPairs` query saved this way replayed with LiquidHaskell's solver
  settings.

  Run `python3 check_len_sum.py` here to build the unchanged built-in
  port twice against fresh copies of LiquidHaskell. The first build
  verifies the guard. Deleting just the additive qualifier leaves the
  subtraction rule of the same name in place and makes LiquidHaskell
  reject `error "wrong length"`.
- For `binary_plus` the measures give the values of the carry and
  the binary numerals. The one signature states that `plus` returns
  their sum.
- For `avl_tree` the node declaration constrains the cached height
  and permits a difference of two. Seven signatures remain after
  deletion tests, for `height`, `create`, `rotr`, `rotl`, `add`,
  `merge` and `remove`. The rotations handle a difference of three,
  the case reached by the callers. Insertion preserves height or
  increases it by one. Deletion preserves height or decreases it by
  one. The proof concerns balance and height alone.
  The upstream [AVL test](https://github.com/ucsd-progsys/liquidhaskell/blob/d82390c815d53461a85aa5eaf0eed660f337f5cf/tests/pos/AVL.hs) has nine one-line
  function signatures (10, 20, 24, 27, 32, 56, 59, 62, 65).
  It covers insertion with tolerance one. The [tutorial](https://github.com/ucsd-progsys/liquidhaskell-tutorial/blob/077437f37e77d13a28ffabbf9be0330f88055ba6/src/Tutorial_12_Case_Study_AVL.lhs#L697-L738)
  also gives one line each to `insert'` and `delete` with separate helpers.

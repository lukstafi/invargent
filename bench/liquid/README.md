# LiquidHaskell ports of the DSolve benchmarks

The Liquid column of #17: each module ports one DSolve benchmark, and the
refinement signatures it needs are the annotation counted against
InvarGenT's none.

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
obligation. Cabal skips a module whose source is unchanged since its last
successful build, even with `-fforce-recomp`; `rm -rf dist-newstyle` forces a
recheck.

## What is counted

Each port is the InvarGenT example `examples/liquid_*.gadt`, not DSolve's
original, so the counts compare the same programs.

- **The library is not counted.** `Arr`, `Mat` and `Ext` state the primitives
  the examples declare as `external`, with the same preconditions: array and
  matrix access, `ffor`, `string_make`, float division, `runtime_failure`.
- **The roots are exported and annotated.** A root is a definition no later
  definition uses, as for the CHC entries. Nothing calls a root, so
  LiquidHaskell cannot infer its precondition; InvarGenT infers it.
- **Everything else is inferred** unless the check fails without a
  signature or a qualifier, and then that line is counted.
- **The annotation** is the lines in `{-@ ... @-}` of a port module. Each is
  needed: `check.py` removes each line in turn and expects UNSAFE.
- **Termination checking is off** for the whole package (`--no-termination`):
  DSolve and InvarGenT check safety only.

`python3 check.py` rechecks every port, shows each annotation line is needed
(or, for a port with none, that a mutation is caught) and prints the table
below. Only when every check passes does it write `../liquidhaskell.tsv` for
`../evaluate.py`; otherwise it names the failures and exits 1.

| port | DSolve program | InvarGenT example | verdict | annotation lines | each needed |
|---|---|---|---|---|---|
| `Dotprod` | dotprod | `liquid_dotprod` | SAFE | 1 | yes |
| `Bcopy` | bcopy | `liquid_bcopy` | SAFE | 1 | yes |
| `Bsearch` | bsearch | `liquid_bsearch` | SAFE | 0 | none to remove; a mutation is UNSAFE |
| `Queen` | queen | `liquid_queen` | SAFE | 1 | yes |
| `Isort` | isort | `liquid_isort` | SAFE | 1 | yes |
| `Tower` | tower | `liquid_tower` | SAFE | 2 | yes |
| `Matmult` | matmult | `liquid_matmult` | SAFE | 1 | yes |
| `Heapsort` | heapsort | `liquid_heapsort` | SAFE | 2 | yes |
| `Fft` | fft | `liquid_fft` | SAFE | 1 | yes |
| `Simplex` | simplex | `liquid_simplex` | SAFE | 1 | yes |
| `Gauss` | gauss | `liquid_gauss` | SAFE | 2 | yes |

## Where a port departs from its example

- Tuple arguments are curried (`bcopy_aux`).
- `div2` and `div4` divide exactly in the examples, over the rationals. Over
  `Int`, assuming `2 v = x` would make every odd argument a contradiction and
  the checks under it vacuous, so `Ext` states floor division,
  `2 v <= x < 2 v + 2`, which is weaker.
- A loop that the example defines inside a branch is defined inside the same
  branch (matmult's `loopi`): a Haskell `where` would scope it over every
  guard, and it would not see the branch's guard.
- `tower` needs the qualifier `v + x <= y` for `move`, whose disks occupy
  `source[s .. s+n-1]`. DSolve also needed one qualifier for tower.
- `gauss` needs the signature of `getRow`: a row is as long as the matrix is
  wide. The qualifier `alen v = mcols m` was not enough.

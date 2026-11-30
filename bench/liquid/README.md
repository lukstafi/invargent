# LiquidHaskell ports of the DSolve benchmarks

The Liquid column of #17: each module ports one DSolve benchmark, and the
refinement signatures it needs are the annotation counted against
InvarGenT's none.

## Toolchain

LiquidHaskell supports one GHC version per release. These ports use
LiquidHaskell 0.9.14.1.1 with GHC 9.14.1 and cabal-install 3.16.1.0, installed
with ghcup (`brew install ghcup`, then `ghcup install ghc 9.14.1` and
`ghcup install cabal 3.16.1.0`). LiquidHaskell calls z3 on `PATH`; 5.4.1 works.
`cabal.project` pins the compiler and the Hackage index state.

```bash
PATH=$HOME/.ghcup/bin:$PATH cabal build
```

The first build compiles LiquidHaskell itself. Each module is checked as it
compiles, and the build reports `LIQUID: SAFE` or the failing subtyping
obligation. Cabal skips a module whose source is unchanged since its last
successful build, even with `-fforce-recomp`; `rm -rf dist-newstyle` forces a
recheck.

## What is counted

- Termination checking is off for the whole package (`--no-termination`):
  DSolve and InvarGenT check safety only.
- Arrays are `Data.Vector`, whose length measure `vlen` and bounds-checked
  `(!)` come from `liquid-vector`.
- LiquidHaskell infers refinements for local definitions. A top-level
  function gets nothing beyond its Haskell type unless it has a signature in
  `{-@ ... @-}`. The annotation of a port is those signatures, plus any
  qualifier or local signature it needs, counted in lines as in DSolve's
  Table 1.

| port | DSolve program | annotation lines | verdict |
|---|---|---|---|
| `Dotprod` | dotprod | 1 | SAFE |

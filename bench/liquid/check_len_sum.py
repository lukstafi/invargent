#!/usr/bin/env python3
"""Check the imported additive LenSum rule on Overview.FlattenPairs.

Read the pinned Cabal files, the unchanged port and the pristine Hackage
source. Match one exact qualifier line in GHC.List_LHAssumptions and the
pinned compiler's type mismatch at the port's error call. We do not parse
other specification layouts, Haskell expressions or diagnostic formats.

Use a fresh private directory per build. Create absent files there and
edit only the unpacked regular specification file. Reject links and all
other file kinds there. Cabal manages its own cache and build products.
"""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from check import HERE, build, path  # noqa: E402

PACKAGE = "liquidhaskell-0.9.14.1.1"
MODULE = "Overview.FlattenPairs"
ADDITION = "qualif LenSum(v:[a], xs:[b], ys:[c]) { len([v]) = (len([xs]) + len([ys])) }\n"


def check(without):
    # An incremental build can reuse the port even after GHC.List_LHAssumptions
    # changes. Build the plugin and its client together from scratch each time.
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        subprocess.run(["cabal", "get", "--pristine", PACKAGE], cwd=root, check=True)
        spec = root / PACKAGE / "src/GHC/List_LHAssumptions.hs"
        if spec.is_symlink() or not spec.is_file():
            raise SystemExit(f"expected a regular file at {spec}")
        lines = spec.read_text(encoding="utf-8").splitlines(keepends=True)
        if lines.count(ADDITION) != 1:
            raise SystemExit("expected one additive LenSum qualifier")
        if without:
            lines.remove(ADDITION)
            spec.write_text("".join(lines), encoding="utf-8")

        for name in ("cabal.project", "cabal.project.freeze"):
            shutil.copyfile(HERE / name, root / name)
        (root / "cabal.project.local").write_text(f"packages: {PACKAGE}\n", encoding="utf-8")
        port = path(MODULE)
        (root / port).parent.mkdir()
        shutil.copyfile(HERE / port, root / port)
        (root / "probe.cabal").write_text(f"""cabal-version: 2.4
name: probe
version: 0.1
library
  exposed-modules: {MODULE}
  build-depends: base, liquidhaskell
  default-language: Haskell2010
  ghc-options: -fplugin=LiquidHaskell -fplugin-opt=LiquidHaskell:--no-termination
""", encoding="utf-8")
        want = "UNSAFE" if without else "SAFE"
        block = build(root, {MODULE: want})[MODULE]
        if without and (f"{port}:11:23: error:\n    Liquid Type Mismatch" not in block
                        or '11 |   | otherwise = error "wrong length"' not in block):
            raise SystemExit(f"expected rejection at the length guard\n{block}")
        print(f"{MODULE} {'without' if without else 'with'} additive LenSum: {want}")


if __name__ == "__main__":
    check(without=False)
    check(without=True)

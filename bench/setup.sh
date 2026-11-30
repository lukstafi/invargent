#!/usr/bin/env bash
# Install the solvers and the LiquidHaskell toolchain that bench/evaluate.py and
# bench/liquid use, at the versions the results were produced with. Each step
# is skipped when its tool is already there at the right version.
#
#   bench/setup.sh            Eldarica, GHC and cabal
#   bench/setup.sh --liquid   also build LiquidHaskell and check the ports
#
# Eldarica goes to $PREFIX (default ~/.local/bin). GHC and cabal come from ghcup,
# which must be installed first: `brew install ghcup` on macOS, or the installer
# at https://www.haskell.org/ghcup/. z3 comes from the system package manager.
set -euo pipefail

PREFIX="${PREFIX:-$HOME/.local/bin}"
ELDARICA_VERSION=2.3
GHC_VERSION=9.14.1
CABAL_VERSION=3.16.1.0
HERE="$(cd "$(dirname "$0")" && pwd)"

say() { printf '%s\n' "$*"; }
die() { printf 'setup: %s\n' "$*" >&2; exit 1; }

sha256() {
  if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -d' ' -f1
  else shasum -a 256 "$1" | cut -d' ' -f1; fi
}

# z3: the checker's solver and Spacer. CI uses 5.4.1.
if command -v z3 >/dev/null; then
  say "z3: $(z3 --version)"
else
  die "z3 is not on PATH: brew install z3, or apt-get install z3"
fi

# Eldarica: the native build of the release, which needs no Java.
case "$(uname -s)-$(uname -m)" in
  Darwin-arm64)
    eld_asset=eldarica-arm64-osx.gz
    eld_sha=8b2d01a7abe5aaa56bf07f3cf657634ca708314844cef2c8f8b92ac1b72ccb93 ;;
  Linux-x86_64)
    eld_asset=eldarica-x86-linux-static.gz
    eld_sha=6815742c34e92d26b379006029eeeb1877757947206b5af9c2f7ff61a5e9440d ;;
  *)
    eld_asset="" ;;
esac
if command -v eld >/dev/null && eld -h 2>&1 | head -1 | grep -q "v$ELDARICA_VERSION\$"; then
  say "eldarica: $(eld -h 2>&1 | head -1) at $(command -v eld)"
elif [ -z "$eld_asset" ]; then
  say "eldarica: no native build for $(uname -s) $(uname -m); the release's" \
      "eldarica-bin-$ELDARICA_VERSION.zip runs on a JVM. Skipping."
else
  tmp="$(mktemp -d)"
  trap 'rm -rf "$tmp"' EXIT
  curl -sSLf -o "$tmp/$eld_asset" \
    "https://github.com/uuverifiers/eldarica/releases/download/v$ELDARICA_VERSION/$eld_asset"
  [ "$(sha256 "$tmp/$eld_asset")" = "$eld_sha" ] \
    || die "eldarica: checksum mismatch for $eld_asset"
  gunzip -c "$tmp/$eld_asset" > "$tmp/eld"
  mkdir -p "$PREFIX"
  install -m 755 "$tmp/eld" "$PREFIX/eld"
  say "eldarica: installed $("$PREFIX/eld" -h 2>&1 | head -1) as $PREFIX/eld"
fi

# GHC and cabal, from ghcup. bench/liquid/cabal.project names ghc-$GHC_VERSION,
# so the defaults ghcup sets do not matter to the build.
command -v ghcup >/dev/null \
  || die "ghcup is not on PATH: brew install ghcup, or see https://www.haskell.org/ghcup/"
ghcup install ghc "$GHC_VERSION"
ghcup install cabal "$CABAL_VERSION"
GHCUP_BIN="$(ghcup whereis bindir)"
say "ghc: $("$GHCUP_BIN/ghc-$GHC_VERSION" --version)"
say "cabal: $("$GHCUP_BIN/cabal-$CABAL_VERSION" --version | head -1)"

if [ "${1:-}" = "--liquid" ]; then
  # The first build compiles LiquidHaskell (several minutes). The versions are
  # those of cabal.project.freeze.
  cd "$HERE/liquid"
  rm -rf dist-newstyle
  PATH="$GHCUP_BIN:$PATH" "$GHCUP_BIN/cabal-$CABAL_VERSION" update
  PATH="$GHCUP_BIN:$PATH" "$GHCUP_BIN/cabal-$CABAL_VERSION" build 2>&1 \
    | sed $'s/\x1b\\[[0-9;]*m//g' | grep -a "LIQUID\|rror" || true
fi

case ":$PATH:" in
  *":$GHCUP_BIN:"*) ;;
  *) say "Add $GHCUP_BIN to PATH, e.g. in ~/.zshenv: export PATH=\"$GHCUP_BIN:\$PATH\"" ;;
esac
case ":$PATH:" in
  *":$PREFIX:"*) ;;
  *) say "Add $PREFIX to PATH for eld." ;;
esac

#!/usr/bin/env bash
# Install the solvers and the LiquidHaskell toolchain that bench/evaluate.py and
# bench/liquid use, at the versions the results were produced with. Each step
# is skipped when its tool is already there at the right version.
#
#   bench/setup.sh            z3, Eldarica, Golem, GHC and cabal
#   bench/setup.sh --solvers  only the solvers: z3, Eldarica and Golem
#   bench/setup.sh --eldarica only Eldarica
#   bench/setup.sh --golem    only Golem
#   bench/setup.sh --liquid   also build LiquidHaskell and check the ports
#
# Eldarica and Golem go to $PREFIX (default ~/.local/bin). GHC and cabal come from ghcup,
# which must be installed first: `brew install ghcup` on macOS, or the installer
# at https://www.haskell.org/ghcup/. z3 goes to $PREFIX on x86_64 Linux; elsewhere
# it comes from the system package manager.
set -euo pipefail

PREFIX="${PREFIX:-$HOME/.local/bin}"
Z3_VERSION=5.4.1
ELDARICA_VERSION=2.3
GOLEM_VERSION=0.9.0
GHC_VERSION=9.14.1
CABAL_VERSION=3.16.1.0
HERE="$(cd "$(dirname "$0")" && pwd)"

say() { printf '%s\n' "$*"; }
die() { printf 'setup: %s\n' "$*" >&2; exit 1; }

mode=""
if [ "$#" -gt 1 ]; then
  die "expected at most one argument (--solvers, --eldarica, --golem or --liquid); got $#"
elif [ "$#" -eq 1 ]; then
  case "$1" in
    --solvers | --eldarica | --golem | --liquid) mode="$1" ;;
    *) die "unknown argument '$1' (expected --solvers, --eldarica, --golem or --liquid)" ;;
  esac
fi

sha256() {
  if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -d' ' -f1
  else shasum -a 256 "$1" | cut -d' ' -f1; fi
}

# Warn when setup chose $PREFIX/$bin but PATH resolves $bin to another file.
warn_if_shadowed() {
  local label="$1" bin="$2" resolved
  # Guard on hashall so `bash +h` does not abort under `set -e`.
  if [[ $- == *h* ]]; then hash -r; fi
  resolved="$(command -v "$bin" || true)"
  if [ -n "$resolved" ] && ! [ "$resolved" -ef "$PREFIX/$bin" ]; then
    say "$label: $resolved comes first on PATH; put $PREFIX ahead of it."
  fi
}

# z3 runs the checker and Spacer. CI uses 5.4.1 for the resource-limited
# moving_interval_guard and moving_native_menu checker tests. On x86_64 Linux
# the release build CI uses goes to $PREFIX; its z3 links libz3 statically.
z3_ok() { [ -f "$1" ] && [ -x "$1" ] && "$1" --version 2>/dev/null | grep -q "version $Z3_VERSION "; }
z3_prefix=""   # set when the z3 to use is $PREFIX/z3, not the one PATH finds
install_z3() {
  z3_path="$(command -v z3 || true)"
  if z3_ok "$z3_path"; then
    say "z3: $("$z3_path" --version) at $z3_path"
  elif z3_ok "$PREFIX/z3"; then
    z3_prefix="$PREFIX"
    say "z3: $("$PREFIX/z3" --version) at $PREFIX/z3"
  elif [ "$(uname -s)-$(uname -m)" = Linux-x86_64 ]; then
    z3_dir=z3-$Z3_VERSION-x64-glibc-2.39
    z3_sha=b548bac48ef2452b4e09ea2945cf4b011d5f43fcf39e4799df268ee7e0769d85
    ztmp="$(mktemp -d)"
    trap 'rm -rf "$ztmp"' EXIT
    curl -sSLf -o "$ztmp/$z3_dir.zip" \
      "https://github.com/Z3Prover/z3/releases/download/z3-$Z3_VERSION/$z3_dir.zip"
    [ "$(sha256 "$ztmp/$z3_dir.zip")" = "$z3_sha" ] \
      || die "z3: checksum mismatch for $z3_dir.zip"
    unzip -q "$ztmp/$z3_dir.zip" "$z3_dir/bin/z3" -d "$ztmp"
    # The release needs glibc 2.39 or later; try it before it replaces anything.
    z3_ok "$ztmp/$z3_dir/bin/z3" \
      || die "z3: the $z3_dir build does not run here; install z3 $Z3_VERSION by hand"
    mkdir -p "$PREFIX"
    [ ! -d "$PREFIX/z3" ] || die "z3: $PREFIX/z3 is a directory"
    install -m 755 "$ztmp/$z3_dir/bin/z3" "$PREFIX/z3"
    rm -rf "$ztmp"
    trap - EXIT
    z3_ok "$PREFIX/z3" \
      || die "z3: installed $PREFIX/z3 does not run; install z3 $Z3_VERSION by hand"
    z3_prefix="$PREFIX"
    say "z3: installed $("$PREFIX/z3" --version) as $PREFIX/z3"
  elif [ -n "$z3_path" ]; then
    say "z3: $("$z3_path" --version), not $Z3_VERSION; resource-limited verdicts may differ."
  else
    die "z3 is not on PATH: brew install z3, or apt-get install z3"
  fi
  if [ -n "$z3_prefix" ]; then
    warn_if_shadowed z3 z3
  fi
}

# Eldarica: the native build of the release, which needs no Java.
eld_ok() {
  [ -f "$1" ] && [ -x "$1" ] \
    && "$1" -h 2>/dev/null | grep -Fx "Eldarica v$ELDARICA_VERSION" >/dev/null
}
install_eldarica() {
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
  local eld_prefix=""
  eld_path="$(command -v eld || true)"
  if eld_ok "$eld_path"; then
    say "eldarica: Eldarica v$ELDARICA_VERSION at $eld_path"
  elif eld_ok "$PREFIX/eld"; then
    eld_prefix="$PREFIX"
    say "eldarica: Eldarica v$ELDARICA_VERSION at $PREFIX/eld"
  elif [ -z "$eld_asset" ]; then
    if [ "${1:-}" = alone ]; then
      die "eldarica: no native build for $(uname -s) $(uname -m); the release's eldarica-bin-$ELDARICA_VERSION.zip runs on a JVM"
    fi
    say "eldarica: no native build for $(uname -s) $(uname -m); the release's" \
        "eldarica-bin-$ELDARICA_VERSION.zip runs on a JVM. Skipping."
  else
    etmp="$(mktemp -d)"
    trap 'rm -rf "$etmp"' EXIT
    curl -sSLf -o "$etmp/$eld_asset" \
      "https://github.com/uuverifiers/eldarica/releases/download/v$ELDARICA_VERSION/$eld_asset"
    [ "$(sha256 "$etmp/$eld_asset")" = "$eld_sha" ] \
      || die "eldarica: checksum mismatch for $eld_asset"
    gunzip -c "$etmp/$eld_asset" > "$etmp/eld"
    mkdir -p "$PREFIX"
    [ ! -d "$PREFIX/eld" ] || die "eldarica: $PREFIX/eld is a directory"
    install -m 755 "$etmp/eld" "$PREFIX/eld"
    rm -rf "$etmp"
    trap - EXIT
    eld_ok "$PREFIX/eld" \
      || die "eldarica: installed $PREFIX/eld did not report Eldarica v$ELDARICA_VERSION"
    eld_prefix="$PREFIX"
    say "eldarica: installed Eldarica v$ELDARICA_VERSION as $PREFIX/eld"
  fi
  if [ -n "$eld_prefix" ]; then
    warn_if_shadowed eldarica eld
  fi
}

# Golem: the release's static build, an archive holding the one binary.
golem_ok() {
  [ -f "$1" ] && [ -x "$1" ] \
    && "$1" --version 2>/dev/null | grep -Fx "Golem $GOLEM_VERSION" >/dev/null
}
install_golem() {
  case "$(uname -s)-$(uname -m)" in
    Darwin-arm64)
      golem_asset=golem-arm-osx.tar.bz2
      golem_sha=a8b9df27a875e24aca8698bcf8a1fd3dbcaf1847d04ede70e1d33f8f02d70afc ;;
    Darwin-x86_64)
      golem_asset=golem-x64-osx.tar.bz2
      golem_sha=0c1a2855b1c64bbb43d472d87794134d2cce2d1df1f7859b8be7bb148eb561ad ;;
    Linux-x86_64)
      golem_asset=golem-x64-linux.tar.bz2
      golem_sha=8209e804c6d4870e52d8d53b605a19145309445bffbd7e89f3ab4db31afdc490 ;;
    *)
      golem_asset="" ;;
  esac
  local golem_prefix=""
  golem_path="$(command -v golem || true)"
  if golem_ok "$golem_path"; then
    say "golem: Golem $GOLEM_VERSION at $golem_path"
  elif golem_ok "$PREFIX/golem"; then
    golem_prefix="$PREFIX"
    say "golem: Golem $GOLEM_VERSION at $PREFIX/golem"
  elif [ -z "$golem_asset" ]; then
    if [ "${1:-}" = alone ]; then
      die "golem: no release build for $(uname -s) $(uname -m)"
    fi
    say "golem: no release build for $(uname -s) $(uname -m). Skipping."
  else
    gtmp="$(mktemp -d)"
    trap 'rm -rf "$gtmp"' EXIT
    curl -sSLf -o "$gtmp/$golem_asset" \
      "https://github.com/usi-verification-and-security/golem/releases/download/v$GOLEM_VERSION/$golem_asset"
    [ "$(sha256 "$gtmp/$golem_asset")" = "$golem_sha" ] \
      || die "golem: checksum mismatch for $golem_asset"
    tar -xjf "$gtmp/$golem_asset" -C "$gtmp" golem
    mkdir -p "$PREFIX"
    [ ! -d "$PREFIX/golem" ] || die "golem: $PREFIX/golem is a directory"
    install -m 755 "$gtmp/golem" "$PREFIX/golem"
    rm -rf "$gtmp"
    trap - EXIT
    golem_ok "$PREFIX/golem" \
      || die "golem: installed $PREFIX/golem did not report Golem $GOLEM_VERSION"
    golem_prefix="$PREFIX"
    say "golem: installed Golem $GOLEM_VERSION as $PREFIX/golem"
  fi
  if [ -n "$golem_prefix" ]; then
    warn_if_shadowed golem golem
  fi
}

case "$mode" in
  --eldarica) install_eldarica alone ;;
  --golem) install_golem alone ;;
  "" | --solvers | --liquid)
    install_z3
    install_eldarica
    install_golem
    ;;
esac

case "$mode" in
  --solvers | --eldarica | --golem)
    case ":$PATH:" in
      *":$PREFIX:"*) ;;
      *) say "Add $PREFIX to PATH for the solvers." ;;
    esac
    exit 0
    ;;
esac

# GHC and cabal, from ghcup. bench/liquid/cabal.project names ghc-$GHC_VERSION,
# so the defaults ghcup sets do not matter to the build.
command -v ghcup >/dev/null \
  || die "ghcup is not on PATH: brew install ghcup, or see https://www.haskell.org/ghcup/"
ghcup install ghc "$GHC_VERSION"
ghcup install cabal "$CABAL_VERSION"
GHCUP_BIN="$(ghcup whereis bindir)"
say "ghc: $("$GHCUP_BIN/ghc-$GHC_VERSION" --version)"
say "cabal: $("$GHCUP_BIN/cabal-$CABAL_VERSION" --version | head -1)"

if [ "$mode" = "--liquid" ]; then
  # The first build compiles LiquidHaskell (several minutes). The versions are
  # those of cabal.project.freeze.
  cd "$HERE/liquid"
  rm -rf dist-newstyle
  # LiquidHaskell runs the z3 it finds on PATH. When the z3 chosen above is
  # $PREFIX/z3, put $PREFIX first; otherwise PATH already finds that z3.
  build_path="${z3_prefix:+$z3_prefix:}$GHCUP_BIN:$PATH"
  PATH="$build_path" "$GHCUP_BIN/cabal-$CABAL_VERSION" update
  PATH="$build_path" "$GHCUP_BIN/cabal-$CABAL_VERSION" build 2>&1 \
    | sed $'s/\x1b\\[[0-9;]*m//g' | grep -a "LIQUID\|rror" || true
fi

case ":$PATH:" in
  *":$GHCUP_BIN:"*) ;;
  *) say "Add $GHCUP_BIN to PATH, e.g. in ~/.zshenv: export PATH=\"$GHCUP_BIN:\$PATH\"" ;;
esac
case ":$PATH:" in
  *":$PREFIX:"*) ;;
  *) say "Add $PREFIX to PATH for the solvers." ;;
esac

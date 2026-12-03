#!/bin/sh
# Copy generated files from a sandboxed Dune build directory back into the
# matching source directory. Resolving the path relative to %{workspace_root}
# keeps nested Dune workspaces writing to InvarGenT's own doc directories.
# Usage: sh copy-to-source.sh <workspace_root> <file>...
set -eu

if [ "$#" -lt 2 ]; then
  echo "usage: copy-to-source.sh <workspace_root> <file>..." >&2
  exit 2
fi

ws=$(cd "$1" && pwd -P)
cur=$(pwd -P)
shift

case "$cur" in
  "$ws"/*) rel=${cur#"$ws"/} ;;
  *)
    echo "copy-to-source.sh: cannot resolve source directory from $cur" >&2
    exit 1
    ;;
esac

cp -f -- "$@" "${DUNE_SOURCEROOT:?}/$rel/"

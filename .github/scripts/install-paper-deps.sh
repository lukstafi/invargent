#!/usr/bin/env bash
# For Paper check: Dune, OCaml and pdftotext, and the TeX packages it names.
set -euo pipefail
exec "${BASH_SOURCE[0]%/*}/install-apt-packages.sh" ocaml-dune ocaml poppler-utils "$@"

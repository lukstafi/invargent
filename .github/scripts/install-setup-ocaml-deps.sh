#!/usr/bin/env bash
# Install what ocaml/setup-ocaml@v3 asks apt for, before that action runs. Its
# own apt-get has no time limit, and a slow runner mirror has held it for 34
# minutes over 35 MB. It finds these packages installed and downloads nothing.
# A package missing from this list is only a slower setup: the action still
# installs it, within the time limit of its step in ci.yml.
set -euo pipefail
exec "${BASH_SOURCE[0]%/*}/install-apt-packages.sh" \
  bubblewrap musl-tools rsync darcs g++-multilib gcc-multilib mercurial

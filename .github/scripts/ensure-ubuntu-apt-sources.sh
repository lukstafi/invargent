#!/usr/bin/env bash
# Work around actions/runner-images#15501: some AWS ubuntu-26.04 runners boot
# with an empty /etc/apt/sources.list.d/ubuntu.sources, leaving apt with only
# packages.microsoft.com so setup-ocaml cannot install musl-tools even after
# its own apt-get update retry. Remove this script and its CI hooks once that
# issue closes.
set -euo pipefail

if apt-cache show musl-tools >/dev/null 2>&1; then
  echo "Ubuntu apt sources healthy (musl-tools available); skipping fallback."
  exit 0
fi

codename=$(
  # shellcheck source=/dev/null
  . /etc/os-release
  printf '%s' "${VERSION_CODENAME:-}"
)
if [ -z "$codename" ]; then
  echo "Could not determine VERSION_CODENAME from /etc/os-release" >&2
  exit 1
fi

echo "musl-tools missing from apt cache; restoring Ubuntu deb822 source for ${codename} (actions/runner-images#15501)."

# Use archive.ubuntu.com rather than the regional EC2 mirror, which stalls
# intermittently on us-west-2 (actions/runner-images#15494).
printf '%s\n' \
  'Types: deb' \
  'URIs: http://archive.ubuntu.com/ubuntu/' \
  "Suites: ${codename} ${codename}-updates ${codename}-security" \
  'Components: main universe' \
  'Signed-By: /usr/share/keyrings/ubuntu-archive-keyring.gpg' \
  | sudo tee /etc/apt/sources.list.d/ubuntu-fallback.sources >/dev/null

sudo apt-get update
apt-cache show musl-tools >/dev/null

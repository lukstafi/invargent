#!/usr/bin/env bash
# Install the named apt packages on an Ubuntu amd64 runner, with a time limit
# on the downloads. Retry only before dpkg runs. Once apt has all the
# archives, install offline and let any install error fail CI.
# The only source file we write is a fresh regular file made by mktemp.
# No caller-supplied path or existing source file is a destination.
set -euo pipefail

packages=("$@")
sources=()

download() {
  # A per-connection timeout never catches a mirror that trickles bytes.
  sudo timeout -k 5s 60s apt-get "${sources[@]}" update --error-on=any &&
    sudo timeout -k 5s "$1" apt-get "${sources[@]}" install -y --download-only "${packages[@]}"
}

if ! download 120s; then
  echo "::warning::Runner apt sources could not supply the packages. Retrying from archive.ubuntu.com."
  # An empty ubuntu.sources (actions/runner-images#15501) takes this path
  # too. Exclude all runner mirrors for both the retry and the install.
  # shellcheck source=/dev/null
  . /etc/os-release
  : "${VERSION_CODENAME:?Missing Ubuntu release codename in /etc/os-release}"
  archive=$(mktemp --suffix=.sources)
  trap 'rm "$archive"' EXIT
  cat > "$archive" <<EOF
Types: deb
URIs: https://archive.ubuntu.com/ubuntu/
Suites: ${VERSION_CODENAME} ${VERSION_CODENAME}-updates ${VERSION_CODENAME}-security
Components: main universe
Signed-By: /usr/share/keyrings/ubuntu-archive-keyring.gpg
EOF
  sources=(-o "Dir::Etc::sourcelist=$archive" -o Dir::Etc::sourceparts=-)
  download 300s
fi

sudo DEBIAN_FRONTEND=noninteractive apt-get "${sources[@]}" install -y --no-download "${packages[@]}"

"""Command-line options that name the binaries a bench test suite runs, and helpers to test them."""

import argparse
import os
from pathlib import Path
import subprocess
import sys


def take_binaries(argv, *options):
    """Split a suite's command line into the binaries it names and unittest's own argv.

    Each option, `--probe-bin` say, is read as `--probe-bin PATH` or `--probe-bin=PATH`, spelled in
    full. The result holds one absolute path per option, or None where the option is absent and the
    suite keeps its default. Every other word goes to unittest in order, so a test name is never
    taken for a binary, whatever the binary is called.

    A named binary that is not an executable file ends the run here with exit status 2. A default
    is not checked: the tests that run no binary need no build.
    """
    parser = argparse.ArgumentParser(
        prog=Path(argv[0]).name, add_help=False, allow_abbrev=False,
        usage="%(prog)s " + " ".join(f"[{option} PATH]" for option in options)
        + " [unittest arguments...]")
    actions = [parser.add_argument(option, type=Path) for option in options]
    known, rest = parser.parse_known_args(argv[1:])
    binaries = []
    for option, action in zip(options, actions):
        path = getattr(known, action.dest)
        if path is not None:
            path = path.absolute()
            if not (path.is_file() and os.access(path, os.X_OK)):
                parser.error(f"{option}: not an executable file: {path}")
        binaries.append(path)
    return binaries, [argv[0], *rest]


def write_wrapper(wrapper, binary):
    """Make `wrapper` run `binary`, and return the marker file that shows it ran.

    The script finds both files beside itself, through `$0`, so no path needs shell quoting.
    """
    Path(f"{wrapper}-binary").symlink_to(binary)
    wrapper.write_text('#!/bin/sh\n: > "$0-ran"\nexec "$0-binary" "$@"\n', encoding="utf-8")
    wrapper.chmod(0o755)
    return Path(f"{wrapper}-ran")


def run_suite(suite, *arguments):
    """Run the suite file `suite` on these command-line arguments, and return the finished process."""
    return subprocess.run([sys.executable, "-B", suite, *arguments],
                          capture_output=True, text=True, timeout=600)

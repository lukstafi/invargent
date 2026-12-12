"""Bound the conflicts reported by ocamlyacc for Parser.mly.

Accept an empty diagnostic or one English conflict summary on stderr, with
either or both conflict kinds. Other diagnostics fail the check. This reads
the summary counts, leaving individual parser states to ocamlyacc -v.
"""

import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


def main(ocamlyacc, grammar):
    with tempfile.TemporaryDirectory() as tmp:
        proc = subprocess.run(
            [ocamlyacc, "-b", str(Path(tmp) / "Parser"), grammar],
            capture_output=True, text=True, check=True,
            env=dict(os.environ, LC_ALL="C"),
        )
    diagnostic = proc.stderr.strip()
    sr = rr = 0
    if diagnostic:
        match = re.fullmatch(
            r"(?:(\d+) shift/reduce conflicts?(?:, (\d+) reduce/reduce conflicts?)?"
            r"|(\d+) reduce/reduce conflicts?)\.",
            diagnostic,
        )
        if match is None:
            sys.exit(f"Unrecognized ocamlyacc diagnostic: {diagnostic}")
        shift_reduce, both_reduce_reduce, only_reduce_reduce = match.groups()
        sr = int(shift_reduce or 0)
        rr = int(both_reduce_reduce or only_reduce_reduce or 0)

    # Baseline from 0f4e8560.
    print(f"Parser.mly: {sr} shift/reduce conflicts, {rr} reduce/reduce conflicts")
    if sr > 44 or rr > 37:
        sys.exit("Parser.mly exceeds the baseline of 44 shift/reduce and 37 reduce/reduce conflicts")


if __name__ == "__main__":
    main(*sys.argv[1:])

"""Record which inputs paper.pdf was built from, and warn when they change.

    paper_digest.py record ROOT RECORD PDF INPUT...
    paper_digest.py check  ROOT RECORD PDF INPUT...

RECORD holds the SHA-256 of PDF and of every INPUT, one `<digest>  <path>`
line per file as `sha256sum` writes it, with paths relative to ROOT. The dune
rules pass the inputs listed in paper-inputs.sexp.

`check` exits 0 when the files differ from RECORD, because an author without
the TeX installation that builds the committed PDF must still be able to land
a change to its inputs. It prints a warning, which GitHub shows as an
annotation on the run. A missing or malformed RECORD is an error.

The digest of PDF itself catches a RECORD committed without its PDF. On a box
that must not commit the PDF, `@paper` still writes a RECORD of the new inputs.

BOUNDARY: this compares the files it is given, byte for byte. An edit that would
not alter the PDF still warns, and a different TeX installation does not. An
input that paper-inputs.sexp omits is absent from the sandbox `@paper` builds in.
`record` replaces a regular file or creates an absent one, in the sandbox dune
gives it. It neither supports nor checks for any other destination kind.
"""

import hashlib
import os
from pathlib import Path
import re
import sys


def digests(root, paths):
    return {Path(os.path.relpath(path, root)).as_posix():
            hashlib.sha256(Path(path).read_bytes()).hexdigest() for path in paths}


def render(files):
    return "".join(f"{digest}  {path}\n" for path, digest in sorted(files.items()))


def parse(text):
    files = {}
    for line in text.splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  (\S.*)", line)
        if match is None or match[2] in files:
            raise ValueError(f"malformed digest line: {line!r}")
        files[match[2]] = match[1]
    return files


def lag(recorded, current, pdf):
    """Say how the files differ from the record, or return None."""
    if pdf not in recorded:
        raise ValueError(f"the record has no digest of {pdf}")
    reasons = []
    if recorded[pdf] != current[pdf]:
        reasons.append("the PDF is not the one its digest file describes")
    for verb, paths in (
        ("changed", [p for p in current if p in recorded and p != pdf
                     and recorded[p] != current[p]]),
        ("added", current.keys() - recorded.keys()),
        ("removed", recorded.keys() - current.keys()),
    ):
        if paths:
            reasons.append(f"inputs {verb} since it was built: {', '.join(sorted(paths))}")
    if not reasons:
        return None
    return (f"{pdf} may lag its sources: {'; '.join(reasons)}. "
            "README.md says how to clear this warning (dune build @paper).")


def main(argv):
    if len(argv) < 5 or argv[0] not in ("record", "check"):
        sys.exit("usage: paper_digest.py record|check ROOT RECORD PDF INPUT...")
    mode, root, record, pdf, *inputs = argv
    current = digests(root, [pdf, *inputs])
    if mode == "record":
        Path(record).write_text(render(current), encoding="utf-8")
        return
    pdf = Path(os.path.relpath(pdf, root)).as_posix()
    message = lag(parse(Path(record).read_text(encoding="utf-8")), current, pdf)
    if message is None:
        print(f"{pdf} was built from the current inputs.")
    elif os.environ.get("GITHUB_ACTIONS") == "true":
        # GitHub reads an annotation from a line of its own, %-escaped.
        escaped = message.replace("%", "%25")
        print(f"::warning file={pdf},title=paper.pdf may lag its sources::{escaped}")
    else:
        print(f"Warning: {message}")


if __name__ == "__main__":
    main(sys.argv[1:])

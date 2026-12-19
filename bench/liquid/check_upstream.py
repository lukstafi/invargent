#!/usr/bin/env python3
"""Check the five annotated DSolve references against two local Git repositories.

Read the README's two pipe tables by exact header, one row per line up to
the next blank line. Cells contain no pipes. Check the links and ranges of
the five counted rows, ignoring link labels, scope prose and uncounted
sources. Read program, example and the last field of ten-column dsolve.tsv.

In the pinned blobs, match column-one {-@ ... @-} blocks beginning with
a listed name and ::. Only loop has a separate metric. We do not parse
Markdown, Haskell or literate markup, search for other counterparts, or
run LiquidHaskell.
"""
import argparse
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
PINS = {
    "liquidhaskell": "d82390c815d53461a85aa5eaf0eed660f337f5cf",
    "liquidhaskell-tutorial": "077437f37e77d13a28ffabbf9be0330f88055ba6",
}
ALGORITHMS = "tests/benchmarks/vector-algorithms-0.5.4.2/Data/Vector/Algorithms"
# The links include context. Derive the narrower ranges from the named signatures.
SOURCES = {
    "dotprod": ("liquidhaskell", "tests/pos/Vector2.hs#L48-L57", ["dotProduct"]),
    "bsearch": ("liquidhaskell", "tests/pos/BinarySearch.hs#L18-L27", ["loop"]),
    "isort": ("liquidhaskell", f"{ALGORITHMS}/Insertion.hs#L52-L99",
              ["sortByBounds", "sortByBounds'"]),
    "matmult": ("liquidhaskell-tutorial", "src/Tutorial_07_Measure_Int.lhs#L525-L738",
                ["for", "vBin", "dotProduct", "matProduct", "transpose", "txgo"]),
    "heapsort": ("liquidhaskell", f"{ALGORITHMS}/Heap.hs#L68-L243",
                 ["sortByBounds", "heapify", "pop", "popTo", "sortHeap", "siftByOffset"]),
}


def table(readme, header):
    if readme.count(header) != 1:
        raise ValueError(f"expected one README table headed {header}")
    rows = {}
    for line in readme[readme.index(header) + 2:]:
        if not line.strip():
            break
        cells = [cell.strip() for cell in line.split("|")]
        if len(cells) != header.count("|") + 1 or cells[0] or cells[-1]:
            raise ValueError(f"malformed README row: {line}")
        name = cells[1]
        if name in rows:
            raise ValueError(f"duplicate README row for {name}")
        rows[name] = cells[2:-1]
    return rows


def signatures(text, names):
    ranges = []
    physical = 0
    found = []
    for block in re.finditer(r"^\{-@(.*?)@-\}", text, re.MULTILINE | re.DOTALL):
        body = block.group(1)
        match = re.match(r"\s*([\w']+)\s*::", body)
        if not match or match[1] not in names:
            continue
        found.append(match[1])
        first = text.count("\n", 0, block.start()) + 1
        lines = [i for i, line in enumerate(body.splitlines(), first)
                 if line.strip() and line.strip() != "/ [hi - lo]"]
        physical += len(lines)
        start, end = lines[0], lines[-1]
        ranges.append(str(start) if start == end else f"{start}–{end}")
    if found != names:
        raise ValueError(f"expected signatures {names}, found {found}")
    return ranges, physical


def reference_counts():
    counts = {}
    for line in (HERE.parent / "dsolve.tsv").read_text(encoding="utf-8").splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        fields = line.split("\t")
        name = fields[0]
        if len(fields) != 10 or fields[1] != f"liquid_{name}" or name in counts:
            raise ValueError(f"malformed or duplicate dsolve.tsv row: {line}")
        counts[name] = fields[-1]
    return counts


def check_counts(label, recorded, missing, actual):
    for name in sorted(recorded.keys() | actual.keys()):
        expected = actual.get(name, missing)
        if recorded.get(name) != expected:
            raise ValueError(f"{name}: {label} signature count should be {expected}, "
                             f"got {recorded.get(name, 'no row')}")


def check(repos):
    readme = (HERE / "README.md").read_text(encoding="utf-8").splitlines()
    ports = table(readme, "| Example | Original | Blind | Minimum | Upstream signatures |")
    sources = table(readme, "| Example | Lines | Source ranges | Scope |")
    counts = {}
    for name, (repo, target, names) in SOURCES.items():
        if name not in sources:
            raise ValueError(f"{name}: missing README source row")
        path = target.split("#")[0]
        text = subprocess.check_output(
            ["git", "--no-replace-objects", "-C", repos[repo], "cat-file", "blob",
             f"{PINS[repo]}:{path}"], encoding="utf-8")
        ranges, physical = signatures(text, names)
        lines, source, _ = sources[name]
        url = f"https://github.com/ucsd-progsys/{repo}/blob/{PINS[repo]}/{target}"
        link = re.fullmatch(r"\[[^\]]+\]\(([^)]+)\) (.+)", source)
        if not link or link[1] != url:
            raise ValueError(f"{name}: expected README link to {url}")
        expected = ", ".join(ranges)
        if link[2] != expected:
            raise ValueError(f"{name}: expected ranges {expected}, got {link[2]}")
        if lines != str(physical):
            raise ValueError(f"{name}: expected {physical} physical lines, got {lines}")
        counts[name] = str(len(ranges))
        print(f"{name}: signatures={len(ranges)}, physical lines={physical}")
    upstream = {name: row[-1] for name, row in ports.items() if name != "Total"}
    check_counts("README", upstream, "—", counts)
    check_counts("dsolve.tsv", reference_counts(), "--", counts)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    for repo in PINS:
        parser.add_argument(repo, type=Path, help=f"Git repository containing {PINS[repo]}")
    try:
        check(vars(parser.parse_args()))
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        raise SystemExit(f"check_upstream: {error}")

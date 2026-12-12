#!/usr/bin/env python3
"""Check every port, count its annotation, and show each annotation is needed.

For each port module: the module must be SAFE as written; with any one of its
annotation lines removed it must be UNSAFE. A port with a mutation (one with no
annotation has one) must be UNSAFE under it, so its verdict is not vacuous.

Writes the table of ports to stdout as Markdown. Only when every port passes
all three checks does it write the counts to ../liquidhaskell.tsv, which
../evaluate.py reads; otherwise it names the failures and exits 1, and the
TSV stays as it was.

Needs ghc and cabal from ghcup on PATH (see ../setup.sh).
"""
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, "src")
BENCH_DIR = os.path.dirname(HERE)
sys.dont_write_bytecode = True
if BENCH_DIR not in sys.path:
    sys.path.insert(0, BENCH_DIR)

import evaluate  # noqa: E402

# Port module -> (DSolve program, InvarGenT example).
PORTS = {
    "Dotprod": ("dotprod", "liquid_dotprod"),
    "Bcopy": ("bcopy", "liquid_bcopy"),
    "Bsearch": ("bsearch", "liquid_bsearch"),
    "Queen": ("queen", "liquid_queen"),
    "Isort": ("isort", "liquid_isort"),
    "Tower": ("tower", "liquid_tower"),
    "Matmult": ("matmult", "liquid_matmult"),
    "Heapsort": ("heapsort", "liquid_heapsort"),
    "Fft": ("fft", "liquid_fft"),
    "Simplex": ("simplex", "liquid_simplex"),
    "Gauss": ("gauss", "liquid_gauss"),
}

# For a port with no annotation: a bug the check must catch.
MUTATIONS = {
    "Bsearch": ("look key vec 0 (size vec - 1)", "look key vec 0 (size vec)"),
}

ANNOTATION = re.compile(r"^\{-@.*@-\}\s*$")


def verdict(module):
    """Build the package; the LiquidHaskell verdict on [module]."""
    out = subprocess.run(["cabal", "build"], cwd=HERE, capture_output=True)
    combined = evaluate.join_output(
        evaluate.decode_output(out.stdout),
        evaluate.decode_output(out.stderr),
    )
    text = re.sub(r"\x1b\[[0-9;]*m", "", combined)
    # The verdict line follows the module's "Compiling" line.
    m = re.search(r"Compiling %s\b.*?\n.*?LIQUID: (SAFE|UNSAFE)" % module, text, re.S)
    if m:
        return m.group(1)
    if "Up to date" in text or out.returncode == 0:
        return "unchanged"
    return "ERROR"


def with_text(path, text, module):
    with open(path, encoding="utf-8") as f:
        original = f.read()
    try:
        with open(path, "w", encoding="utf-8") as f:
            f.write(text)
        return verdict(module)
    finally:
        with open(path, "w", encoding="utf-8") as f:
            f.write(original)


def main():
    rows = []
    for module, (program, example) in PORTS.items():
        path = os.path.join(SRC, module + ".hs")
        with open(path, encoding="utf-8") as f:
            source = f.read()
        lines = source.splitlines(keepends=True)
        annots = [i for i, l in enumerate(lines) if ANNOTATION.match(l)]
        # As written. A trailing blank line forces a recheck.
        safe = with_text(path, source + "\n", module)
        needed, unneeded = [], []
        for i in annots:
            v = with_text(path, "".join(lines[:i] + lines[i + 1:]), module)
            (needed if v == "UNSAFE" else unneeded).append(lines[i].strip())
        mutation = ""
        if module in MUTATIONS:
            old, new = MUTATIONS[module]
            assert old in source, (module, old)
            mutation = with_text(path, source.replace(old, new), module)
        rows.append((module, program, example, safe, len(annots), needed, unneeded, mutation))
        print("%-9s %s, %d annotation lines, %d needed%s" % (
            module, safe, len(annots), len(needed),
            ", mutation " + mutation if mutation else ""), file=sys.stderr)
    failures = []
    for module, program, example, safe, n, needed, unneeded, mutation in rows:
        if safe != "SAFE":
            failures.append("%s is %s as written" % (module, safe))
        for line in unneeded:
            failures.append("%s stays SAFE without %s" % (module, line))
        if module in MUTATIONS and mutation != "UNSAFE":
            failures.append("%s is %s under its mutation" % (module, mutation))
        if n == 0 and module not in MUTATIONS:
            failures.append("%s has no annotation and no mutation" % module)
    print("| port | DSolve program | InvarGenT example | verdict | annotation lines | each needed |")
    print("|---|---|---|---|---|---|")
    for module, program, example, safe, n, needed, unneeded, mutation in rows:
        check = ("yes" if not unneeded else "no: " + "; ".join(unneeded)) if n else \
            ("none to remove; a mutation is " + mutation if mutation else "none to remove")
        print("| `%s` | %s | `%s` | %s | %d | %s |" % (module, program, example, safe, n, check))
    if failures:
        for f in failures:
            print("check.py: " + f, file=sys.stderr)
        print("check.py: not writing ../liquidhaskell.tsv", file=sys.stderr)
        sys.exit(1)
    with open(os.path.join(HERE, "..", "liquidhaskell.tsv"), "w", encoding="utf-8") as f:
        f.write("# LiquidHaskell ports (bench/liquid), written by bench/liquid/check.py\n")
        f.write("# after every check passed: SAFE as written, each annotation line needed,\n")
        f.write("# each mutation caught.\n")
        f.write("# example\tport\tverdict\tannotation_lines\tall_needed\n")
        for module, program, example, safe, n, needed, unneeded, mutation in rows:
            f.write("%s\t%s\t%s\t%d\tyes\n" % (example, module, safe, n))


if __name__ == "__main__":
    main()

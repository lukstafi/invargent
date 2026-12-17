#!/usr/bin/env python3
"""Recheck the two DSolve series and the overview before publishing counts.

Read only the listed Haskell modules. In the two series each refinement is
one standalone {-@ ... @-} line. In Overview, keep the measure and data
declarations fixed and delete one single-line signature or qualifier at a
time. Reject other layouts of these delimiters. We do not parse Haskell,
quasiquotes, CPP, imported specifications or external reference sources.
Read serial Cabal/GHC output, with one Liquid verdict per compiled module.

Build and vary fresh regular files in a private temporary directory. In a
trusted checkout with stable paths, create ../liquidhaskell.tsv if absent
or overwrite a regular file only after all checks pass. Refuse symlinks
(including descriptor links), FIFOs, devices, directories and other kinds.
"""
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parent))
from evaluate import decode_output  # noqa: E402

PORTS = ("Dotprod", "Bcopy", "Bsearch", "Queen", "Isort", "Tower", "Matmult",
         "Heapsort", "Fft", "Simplex", "Gauss")
OVERVIEW = ("Overview.FlattenPairs", "Overview.CustomList", "Overview.BinaryPlus", "Overview.AvlTree")
MUTATIONS = {
    "Overview.FlattenPairs": ("x : y : flattenPairs xs", "x : flattenPairs xs"),
    "Bsearch": ("look key vec 0 (size vec - 1)", "look key vec 0 (size vec)"),
    "Blind.Bsearch": ("go 0 (size a - 1)", "go 0 (size a)"),
}


def path(module):
    if "." in module:
        return Path(*module.split(".")).with_suffix(".hs")
    return Path("src", module + ".hs")


def annotations(module, lines):
    in_data = False
    for i, line in enumerate(lines):
        if in_data:
            if line.strip() == "@-}":
                in_data = False
                continue
        elif module in OVERVIEW and line.startswith("{-@ data "):
            in_data = True
            line = line[3:]
        elif (line.startswith("{-@ ") and line.rstrip().endswith(" @-}")
              and line.count("{-@") == line.count("@-}") == 1):
            if module in OVERVIEW and line.startswith("{-@ measure "):
                continue
            if not (line.startswith("{-@ qualif ") or " :: " in line):
                raise ValueError(f"{module}: unknown annotation {line}")
            yield i
            continue
        if "{-@" in line or "@-}" in line:
            raise ValueError(f"{module}: unexpected annotation layout on line {i+1}")
    if in_data:
        raise ValueError(f"{module}: unclosed data declaration")


def build(root, expected):
    run = subprocess.run(["cabal", "build", "-j1", "--ghc-options=-j1"], cwd=root,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    text = re.sub(r"\x1b\[[0-9;]*m", "", decode_output(run.stdout))
    # A control can also rebuild the previous module after its restoration.
    parts = re.split(r"(?m)^\[\s*\d+ of \d+\] Compiling (\S+)", text)
    verdicts = {name: re.findall(r"LIQUID: (SAFE|UNSAFE)\b", block)
                for name, block in zip(parts[1::2], parts[2::2])}
    for name, want in expected.items():
        if verdicts.get(name) != [want] or (run.returncode == 0) != (want == "SAFE"):
            print(text[-3000:], file=sys.stderr)
            raise SystemExit(f"{name}: expected {want}, got {verdicts.get(name)} "
                             f"(cabal exit {run.returncode})")


def controls(root, module):
    file = root / path(module)
    source = file.read_text(encoding="utf-8")
    lines = source.splitlines(keepends=True)
    indices = list(annotations(module, lines))
    if not indices and module not in MUTATIONS:
        raise ValueError(f"{module}: no negative control")
    try:
        for i in indices:
            print(f"{module}: deleting {lines[i].strip()}", flush=True, file=sys.stderr)
            file.write_text("".join(lines[:i] + lines[i+1:]), encoding="utf-8")
            build(root, {module: "UNSAFE"})
        if module in MUTATIONS:
            old, new = MUTATIONS[module]
            if source.count(old) != 1:
                raise ValueError(f"{module}: cannot identify mutation site")
            file.write_text(source.replace(old, new), encoding="utf-8")
            build(root, {module: "UNSAFE"})
    finally:
        file.write_text(source, encoding="utf-8")
    print(f"{module}: SAFE, {len(indices)} deletions + "
          f"{int(module in MUTATIONS)} mutations UNSAFE", file=sys.stderr)
    return len(indices)


def main():
    modules = [prefix + port for port in PORTS for prefix in ("", "Blind.")]
    modules.extend(OVERVIEW)
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        for file in ("cabal.project", "cabal.project.freeze", "invargent-liquid-ports.cabal"):
            shutil.copyfile(HERE / file, root / file)
        for module in [*modules, "Arr", "Mat", "Ext"]:
            dest = root / path(module)
            dest.parent.mkdir(exist_ok=True)
            shutil.copyfile(HERE / path(module), dest)
        build(root, dict.fromkeys(modules, "SAFE"))
        counts = {module: controls(root, module) for module in modules}

    rows = ["# LiquidHaskell ports checked by bench/liquid/check.py",
            "# Both SAFE, every deletion and mutation UNSAFE.",
            "# example\tport\tverdict\tannotation_lines\tall_needed\toriginal\tblind"]
    print("| port | original | blind | minimum |")
    print("|---|---:|---:|---:|")
    for port in PORTS:
        blind = "Blind." + port
        best = min((port, blind), key=counts.get)
        print(f"| {port} | {counts[port]} | {counts[blind]} | {counts[best]} |")
        rows.append(f"liquid_{port.lower()}\t{best}\tSAFE\t{counts[best]}\tyes"
                    f"\t{counts[port]}\t{counts[blind]}")
    table = HERE.parent / "liquidhaskell.tsv"
    if table.is_symlink() or (table.exists() and not table.is_file()):
        raise SystemExit(f"refusing non-regular {table}")
    table.write_text("\n".join(rows) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()

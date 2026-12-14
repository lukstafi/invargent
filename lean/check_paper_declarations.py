#!/usr/bin/env python3
"""Check FSCD declaration maps against a current `lake build` in lean/.

Read only the file-and-name cells of appendix.tex's tab:one-mech and the
tables under `## Declaration map` in lean/JCA/*/README.md. Each group
pairs one or more Lean source paths with a list of declaration names.
Ordinary prose, examples and module links outside these maps are exposition.
The check tests name and defining module, without comparing theorem statements.
"""

import json
from pathlib import Path
import re
import subprocess
import sys


LEAN = Path(__file__).resolve().parent
APPENDIX = LEAN.parent / "jca/paper/sections/appendix.tex"
TILING_MAP = LEAN / "JCA/Tiling/README.md"
NAME = r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*"
SOURCE = r"[A-Za-z0-9_./-]+\.lean"


def require_match(pattern, text):
    match = re.fullmatch(pattern, text, re.ASCII | re.S)
    if match is None:
        raise ValueError(f"unexpected declaration map entry: {text.strip()}")
    return match.groups()


def paper_map():
    source = APPENDIX.read_text(encoding="utf-8")
    tables = re.findall(r"\\begin\{table\}(.*?)\\end\{table\}", source, re.S)
    table, = [table for table in tables if r"\label{tab:one-mech}" in table]
    body, = re.findall(r"\\midrule\s*(.*?)\s*\\bottomrule", table, re.S)
    *rows, end = body.split(r"\\")
    if not rows or end.strip():
        raise ValueError("expected terminated rows in tab:one-mech")
    for row in rows:
        _, entries = row.split("&")
        groups = re.split(r"\.\s+", entries.strip())
        if not groups[-1].endswith("."):
            raise ValueError(f"expected a final period in {entries.strip()}")
        groups[-1] = groups[-1][:-1]
        for index, group in enumerate(groups):
            file, names = require_match(rf"\\code\{{({SOURCE})\}}:\s*(.*)", group)
            file = Path(file)
            if index == 0:
                directory = file.parent
                namespace = ".".join(("JCA", *directory.parts))
            else:
                file = directory / file
            names = [require_match(rf"\\code\{{({NAME})\}}", name.strip())[0]
                     for name in names.replace(r"\_", "_").split(",")]
            yield from citations(names, [LEAN / "JCA" / file], namespace)


def readme_map(path):
    source = path.read_text(encoding="utf-8")
    sections = re.split(r"^## ", source, flags=re.M)
    maps = [section for section in sections[1:] if section.startswith("Declaration map\n")]
    if not maps and path != TILING_MAP:
        return
    section, = maps
    _, opening, *lines = [line.strip() for line in section.splitlines() if line.strip()]
    namespace, = require_match(rf"All names below are in `({NAME})` unless qualified\.", opening)
    if len(lines) < 3 or lines[:2] != ["| Paper step | File and declarations |", "| --- | --- |"]:
        raise ValueError("expected the Paper step / File and declarations table")
    for row in lines[2:]:
        entries, = require_match(r"\|[^|]+\|\s*([^|]+?)\s*\|", row)
        for group in entries.split("; "):
            links, names = group.split(" — ")
            files = [path.parent / require_match(rf"\[[^\]]+\]\(({SOURCE})\)", link)[0]
                     for link in links.split(", ")]
            names = [require_match(rf"`({NAME})`", name)[0] for name in names.split(", ")]
            yield from citations(names, files, namespace)


def citations(names, files, namespace):
    modules = []
    historical = LEAN.parent / "jca/agent-collab"
    for path in files:
        path = path.resolve()
        if not path.is_file():
            raise ValueError(f"missing Lean file {path}")
        if path.is_relative_to(LEAN / "JCA"):
            module = ".".join(path.relative_to(LEAN).with_suffix("").parts)
        elif path.parent == historical:
            module = f"«{path.stem}»"
        else:
            raise ValueError(f"Lean file outside JCA and its historical notes: {path}")
        modules.append(module)
    for name in names:
        if not name.startswith("JCA.") and not all(mod.startswith("«") for mod in modules):
            name = f"{namespace}.{name}"
        yield name, modules


def main():
    source = ["""import JCA
import Lean
open Lean Elab Command in
private def checkDeclaration (source : String) (name : Name) (modules : List Name) : CommandElabM Unit := do
  let env ← getEnv
  let some i := env.getModuleIdxFor? name
    | throwError "{source}: unknown declaration {name} (cited in {modules})"
  let actual := env.header.moduleNames[i.toNat]!
  unless modules.contains actual do
    throwError "{source}: {name} is defined in {actual}, cited in {modules}"
"""]
    readmes = sorted(set(LEAN.glob("JCA/*/README.md")) | {TILING_MAP})
    maps = [(APPENDIX, paper_map())]
    maps.extend((path, readme_map(path)) for path in readmes)
    count = 0
    for path, entries in maps:
        location = path.relative_to(LEAN.parent).as_posix()
        try:
            for name, modules in entries:
                candidates = ", ".join(f"`{module}" for module in modules)
                source.append(f"run_cmd checkDeclaration {json.dumps(location)} `{name} [{candidates}]")
                count += 1
        except (OSError, ValueError) as exc:
            print(f"{location}: {exc}", file=sys.stderr)
            return 1
    result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=LEAN,
                            input="\n".join(source) + "\n", text=True)
    if result.returncode == 0:
        print(f"Checked {count} FSCD Lean declaration citations")
    return result.returncode


if __name__ == "__main__":
    sys.exit(main())

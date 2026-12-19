#!/usr/bin/env python3
r"""Check paper declaration maps and Lean PR paths after lake build (Python 3.11+).

Read the file-and-name cells of FSCD's tab:one-mech and tab:des-mech,
literal two-argument \leandecl citations in the ICFP appendix and tables
under ## Declaration map in lean/JCA/*/README.md. These are source formats:
no TeX expansion, prose references, statement comparison or Markdown rendering.

Use the local lean_lib roots and srcDir entries of lakefile.toml (no
package dependencies) and Lean's transitive imports. Accept the workflow's
block on / pull_request / paths list of single-quoted literals and lean/**
only. Do not interpret general YAML, other globs or push filters.
"""

from functools import partial
import json
from pathlib import Path
import re
import subprocess
import sys
import tomllib


LEAN = Path(__file__).resolve().parent
APPENDIX = LEAN.parent / "jca/paper/sections/appendix.tex"
DESIGNATED = APPENDIX.with_name("designated.tex")
ICFP = LEAN.parent / "doc/icfp27/appendix.tex"
WORKFLOW = LEAN.parent / ".github/workflows/lean.yml"
TILING_MAP = LEAN / "JCA/Tiling/README.md"
NAME = r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*"
SOURCE = r"[A-Za-z0-9_./-]+\.lean"


def require_match(pattern, text):
    match = re.fullmatch(pattern, text, re.ASCII | re.S)
    if match is None:
        raise ValueError(f"unexpected declaration map entry: {text.strip()}")
    return match.groups()


def paper_map(source, label, base=None):
    tables = re.findall(r"\\begin\{table\}(.*?)\\end\{table\}", source, re.S)
    table, = [table for table in tables if rf"\label{{{label}}}" in table]
    body, = re.findall(r"\\midrule\s*(.*?)\s*\\bottomrule", table, re.S)
    *rows, end = body.split(r"\\")
    if not rows or end.strip():
        raise ValueError(f"expected terminated rows in {label}")
    for row in rows:
        _, entries = re.split(r"(?<!\\)&", row)
        groups = re.split(r"\.\s+", entries.strip())
        if not groups[-1].endswith("."):
            raise ValueError(f"expected a final period in {entries.strip()}")
        groups[-1] = groups[-1][:-1]
        directory = base
        for index, group in enumerate(groups):
            file, names = require_match(rf"\\code\{{({SOURCE})\}}:\s*(.*)", group)
            file = Path(file)
            # In tab:one-mech the first file sets the directory for its row.
            # In tab:des-mech only paths starting with JCA/ leave Designated.
            if index == 0 and base is None:
                directory = file.parent
                file = Path(file.name)
            namespace = ".".join(("JCA", *directory.parts))
            root = LEAN if file.parts[0] == "JCA" else LEAN / "JCA" / directory
            names = [require_match(rf"\\code\{{({NAME})\}}", name.strip())[0]
                     for name in names.replace(r"\_", "_").split(",")]
            yield from citations(names, [root / file], namespace)


def icfp_map(source):
    definition = r"\newcommand{\leandecl}[2]{\texttt{#2}}"
    _, body = source.split(definition)
    _, steps = body.split(r"\paragraph{Machine-checked steps}")
    steps = steps.split(r"\ifdraft")[0]
    if r"\leandecl" not in steps or r"\texttt" in steps.replace(r"\texttt{InvarGenT}", ""):
        raise ValueError(r"use \leandecl for the machine-checked steps")
    for entry in body.split(r"\leandecl")[1:]:
        match = re.match(rf"\{{({NAME})\}}\{{({NAME})\}}", entry.replace(r"\_", "_"), re.ASCII)
        if not match:
            raise ValueError(f"malformed Lean citation: {entry[:80]}")
        module, name = match.groups()
        yield f"InvarGenT.{name}", [module]


def readme_map(source, path):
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


def lake_imports():
    lake = tomllib.loads((LEAN / "lakefile.toml").read_text(encoding="utf-8"))
    libraries = lake["lean_lib"]
    roots = [root for lib in libraries for root in lib.get("roots", [lib["name"]])]
    if not roots or lake.get("srcDir", ".") != ".":
        raise ValueError("expected Lean library roots relative to lean/")
    dirs = sorted({lib.get("srcDir", ".") for lib in libraries})
    for root in roots:
        yield f"import {root}"
    yield "import Lean"
    # Ask the same environment that resolves citations for its local sources.
    yield """open Lean in
run_cmd do
  let dirs : SearchPath := %s
  let mut paths := #[]
  for mod in (← getEnv).header.moduleNames do
    if let some path ← SearchPath.findModuleWithExt dirs "lean" mod then
      paths := paths.push path.toString
  IO.println ("sources: " ++ (toJson paths).compress)
""" % json.dumps(dirs)


def check_paths(workflow, maps, sources):
    lines = workflow.splitlines()
    lines = [line for line in lines if line.strip() and not line.lstrip().startswith("#")]
    start = lines.index("on:")
    if lines[start + 1:start + 3] != ["  pull_request:", "    paths:"]:
        raise ValueError("expected on / pull_request / paths in lean.yml")
    paths = set()
    for line in lines[start + 3:lines.index("  push:", start)]:
        path, = require_match(r"      - '(lean/\*\*|[a-zA-Z0-9_./-]+)'", line)
        paths.add(path)
    expected = {"lean/**"}
    for path in [WORKFLOW, *maps, *sources]:
        if not path.is_relative_to(LEAN):
            expected.add(path.relative_to(LEAN.parent).as_posix())
    if paths != expected:
        raise ValueError(f"lean.yml pull_request paths: missing {sorted(expected - paths)}, "
                         f"unexpected {sorted(paths - expected)}")


PAPERS = {
    APPENDIX: partial(paper_map, label="tab:one-mech"),
    DESIGNATED: partial(paper_map, label="tab:des-mech", base=Path("Designated")),
    ICFP: icfp_map,
}


def check_declarations(maps):
    source = list(lake_imports())
    source.append("""
open Lean Elab Command in
private def checkDeclaration (source : String) (name : Name) (modules : List Name) : CommandElabM Unit := do
  let env ← getEnv
  let some i := env.getModuleIdxFor? name
    | throwError "{source}: unknown declaration {name} (cited in {modules})"
  let actual := env.header.moduleNames[i.toNat]!
  unless modules.contains actual do
    throwError "{source}: {name} is defined in {actual}, cited in {modules}"
""")
    count = 0
    for path, text in maps.items():
        location = path.relative_to(LEAN.parent).as_posix()
        try:
            reader = PAPERS.get(path, partial(readme_map, path=path))
            for name, modules in reader(text):
                candidates = ", ".join(f"`{module}" for module in modules)
                source.append(f"run_cmd checkDeclaration {json.dumps(location)} `{name} [{candidates}]")
                count += 1
        except (OSError, ValueError) as exc:
            raise ValueError(f"{location}: {exc}") from exc
    result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=LEAN,
                            input="\n".join(source) + "\n", text=True, stdout=subprocess.PIPE)
    lines = result.stdout.splitlines()
    if result.returncode:
        raise ValueError("\n".join(line for line in lines if not line.startswith("sources: ")))
    paths, = [line.removeprefix("sources: ") for line in lines if line.startswith("sources: ")]
    return count, [(LEAN / path).resolve() for path in json.loads(paths)]


def main():
    readmes = sorted(set(LEAN.glob("JCA/*/README.md")) | {TILING_MAP})
    maps = {path: path.read_text(encoding="utf-8") for path in [*PAPERS, *readmes]}
    count, sources = check_declarations(maps)
    check_paths(WORKFLOW.read_text(encoding="utf-8"), maps, sources)
    print(f"Checked {count} Lean declaration citations and PR paths for the maps "
          f"and {len(sources)} Lean sources")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError) as exc:
        sys.exit(str(exc))

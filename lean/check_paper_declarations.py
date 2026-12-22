#!/usr/bin/env python3
r"""Check paper declaration maps and Lean PR paths after lake build (Python 3.11+).

Read the file-and-name cells of FSCD's tab:one-mech and tab:des-mech,
tables under ## Declaration map in lean/JCA/*/README.md, and literal
\leandecl[Namespace]{Module}{Name} and \leanmod{Module} citations in the ICFP
appendix and sec-checker.tex. The ICFP paper.tex must define both macros once,
exactly as LEAN_MACROS spells them. Follow \input{name} from paper.tex,
nested inputs too; every input is a Lean PR path, and no input but the two
read ones may use the macros. Refuse the other inclusion commands that
INCLUSION lists, and a citation right after a control word, which is how
\def, \let or \newcommand would redefine a macro. In the appendix's
Machine-checked steps and in sec-checker.tex from its marker comment to the
next subsection, every \texttt must be one of these citations.
These are source formats: no TeX expansion, comment stripping, other macro
spellings, file reads other than INCLUSION's commands (\openin, \read, names
built with \csname, macros that expand to an inclusion), raw \texttt names
elsewhere in the paper, the prose's pairing of a name with a module, statement
comparison or Markdown rendering.

Use the local lean_lib roots and srcDir entries of lakefile.toml (no
package dependencies) and Lean's transitive imports. Accept the workflow's
block on / pull_request / paths list of single-quoted literals and lean/**
only. Do not interpret general YAML, other globs or push filters.
"""

import sys

if sys.version_info < (3, 11):
    sys.exit("check_paper_declarations.py needs Python 3.11 or later for tomllib. "
             f"{sys.executable} is Python {'.'.join(map(str, sys.version_info[:3]))}.")

from functools import partial
import json
from pathlib import Path
import re
import subprocess
import tomllib
from typing import NamedTuple


LEAN = Path(__file__).resolve().parent
APPENDIX = LEAN.parent / "jca/paper/sections/appendix.tex"
DESIGNATED = APPENDIX.with_name("designated.tex")
ICFP = LEAN.parent / "doc/icfp27/appendix.tex"
ICFP_PAPER = ICFP.with_name("paper.tex")
ICFP_CHECKER = ICFP.with_name("sec-checker.tex")
WORKFLOW = LEAN.parent / ".github/workflows/lean.yml"
TILING_MAP = LEAN / "JCA/Tiling/README.md"
NAME = r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*"
SOURCE = r"[A-Za-z0-9_./-]+\.lean"


class DeclarationCitation(NamedTuple):
    """A declaration cited as defined in one of modules."""
    name: str
    modules: list


class ModuleCitation(NamedTuple):
    """A module cited without a declaration."""
    module: str

    @property
    def modules(self):
        return [self.module]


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


LEAN_MACROS = (r"\newcommand{\leandecl}[3][]{\texttt{#3}}",
               r"\newcommand{\leanmod}[1]{\texttt{#1}}")
LEAN_CITE = re.compile(r"\\lean(?:decl|mod)(?![A-Za-z])")
# The inclusion commands of LaTeX and of the import and subfiles packages, and
# any \input but \input{name}.
INCLUSION = re.compile(r"\\input(?!\{[\w.-]+\})|\\(?:include|InputIfFileExists|@{1,2}input"
                       r"|(?:sub)?(?:import|inputfrom|includefrom)|subfile)(?![A-Za-z])",
                       re.ASCII)
CITATION = re.compile(rf"\\leandecl(?:\[({NAME})\])?\{{({NAME})\}}\{{({NAME})\}}"
                      rf"|\\leanmod\{{({NAME})\}}", re.ASCII)


def icfp_preamble(source):
    """Check the macros that print ICFP citations; paper.tex itself cites nothing."""
    rest = source
    for macro in LEAN_MACROS:
        if rest.count(macro) != 1:
            raise ValueError(f"expected one {macro}")
        rest = rest.replace(macro, "")
    if LEAN_CITE.search(rest):
        raise ValueError(r"cite Lean names in a section the checker reads, not in paper.tex")
    for path, text in icfp_inputs(source):
        if path not in PAPERS and LEAN_CITE.search(text):
            raise ValueError(f"{path.name} cites Lean names, and the checker does not read it")
    yield from ()


def icfp_inputs(source):
    r"""Yield each file and its text that paper.tex reaches through \input{name}, nested ones too.

    Only a bare name in doc/icfp27 is accepted; INCLUSION's commands are refused.
    """
    seen, pending = set(), [source]
    while pending:
        text = pending.pop()
        if found := INCLUSION.search(text):
            raise ValueError(rf"include ICFP sources only by \input{{name}} from doc/icfp27, "
                             rf"not {text[found.start():][:40]}")
        for name in re.findall(r"\\input\{([\w.-]+)\}", text, re.ASCII):
            path = ICFP_PAPER.with_name(name if name.endswith(".tex") else f"{name}.tex")
            if path not in seen:
                seen.add(path)
                pending.append(path.read_text(encoding="utf-8"))
                yield path, pending[-1]


def icfp_map(source, start, end, allowed=()):
    """Yield ICFP citations after checking that [start, end) cites only through them."""
    if source.count(start) != 1:
        raise ValueError(f"expected one {start}")
    region = source.split(start)[1].split(end)[0]
    for text in allowed:
        region = region.replace(text, "")
    if not LEAN_CITE.search(region) or r"\texttt" in region:
        raise ValueError(r"use \leandecl and \leanmod for the Lean names after " + start)
    text = source.replace(r"\_", "_")
    for found in LEAN_CITE.finditer(text):
        # The whole text before the citation: a bounded look-back lets padding through.
        if re.search(r"\\[A-Za-z]+\*?\s*\{?\s*\Z", text[:found.start()], re.ASCII):
            raise ValueError(f"a Lean citation must not follow a command: "
                             f"{text[:found.start()][-40:]}{text[found.start():][:40]}")
        match = CITATION.match(text, found.start())
        if not match:
            raise ValueError(f"malformed Lean citation: {text[found.start():][:80]}")
        namespace, module, name, cited = match.groups()
        if cited:
            yield ModuleCitation(f"InvarGenT.{cited}")
        else:
            yield DeclarationCitation(".".join(filter(None, ("InvarGenT", namespace, name))),
                                      [module])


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
        yield DeclarationCitation(name, modules)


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
    ICFP_PAPER: icfp_preamble,
    ICFP: partial(icfp_map, start=r"\paragraph{Machine-checked steps}", end=r"\ifdraft",
                  allowed=[r"\texttt{InvarGenT}"]),
    ICFP_CHECKER: partial(icfp_map, end=r"\subsection",
                          start="% lean/check_paper_declarations.py checks every Lean citation"),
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

open Lean Elab Command in
private def checkModule (source : String) (module : Name) : CommandElabM Unit := do
  unless (← getEnv).header.moduleNames.contains module do
    throwError "{source}: unknown module {module}"
""")
    count = 0
    for path, text in maps.items():
        location = path.relative_to(LEAN.parent).as_posix()
        try:
            reader = PAPERS.get(path, partial(readme_map, path=path))
            for citation in reader(text):
                if isinstance(citation, ModuleCitation):
                    source.append(f"run_cmd checkModule {json.dumps(location)} `{citation.module}")
                else:
                    candidates = ", ".join(f"`{module}" for module in citation.modules)
                    source.append(f"run_cmd checkDeclaration {json.dumps(location)} "
                                  f"`{citation.name} [{candidates}]")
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
    # A citation added to any ICFP input must run this check on its own PR.
    inputs = [path for path, _ in icfp_inputs(maps[ICFP_PAPER])]
    check_paths(WORKFLOW.read_text(encoding="utf-8"), [*maps, *inputs], sources)
    print(f"Checked {count} Lean citations and PR paths for the maps, "
          f"{len(inputs)} ICFP inputs and {len(sources)} Lean sources")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError) as exc:
        sys.exit(str(exc))
